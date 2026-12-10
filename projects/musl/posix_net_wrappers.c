/* Pure-C POSIX networking & host/service DB wrappers (0 TCB — run on Semantics.step). */

#include <arpa/inet.h>
#include <errno.h>
#include <netdb.h>
#include <netinet/in.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/epoll.h>
#include <sys/socket.h>

ssize_t send(int fd, const void *buf, size_t len, int flags)
{
	return sendto(fd, buf, len, flags, NULL, 0);
}

ssize_t recv(int fd, void *buf, size_t len, int flags)
{
	return recvfrom(fd, buf, len, flags, NULL, NULL);
}

int epoll_create(int size)
{
	if (size <= 0) {
		errno = EINVAL;
		return -1;
	}
	return epoll_create1(0);
}

static size_t align8_pad(const char *p)
{
	uintptr_t u = (uintptr_t)p;
	return (8u - (size_t)(u & 7u)) & 7u;
}

static int pack_hostent(const char *hname, int af, size_t alen,
                        const unsigned char *addrs, size_t naddrs,
                        struct hostent *ret, char *buf, size_t buflen,
                        struct hostent **res, int *h_errnop)
{
	size_t pad = buf ? align8_pad(buf) : 0;
	size_t aliases_off = pad;
	size_t list_off = aliases_off + sizeof(char *);
	size_t addrs_off = list_off + (naddrs + 1u) * sizeof(char *);
	size_t name_off = addrs_off + naddrs * alen;
	size_t name_len = strlen(hname);
	size_t needed = name_off + name_len + 1u;

	if (!buf || needed > buflen) {
		*res = NULL;
		if (h_errnop) *h_errnop = -1;
		return ERANGE;
	}
	char **aliases = (char **)(buf + aliases_off);
	aliases[0] = NULL;
	char **addr_list = (char **)(buf + list_off);
	for (size_t i = 0; i < naddrs; i++) {
		char *dst = buf + addrs_off + i * alen;
		memcpy(dst, addrs + i * alen, alen);
		addr_list[i] = dst;
	}
	addr_list[naddrs] = NULL;
	char *name_dst = buf + name_off;
	memcpy(name_dst, hname, name_len + 1u);

	ret->h_name = name_dst;
	ret->h_aliases = aliases;
	ret->h_addrtype = af;
	ret->h_length = (int)alen;
	ret->h_addr_list = addr_list;
	*res = ret;
	if (h_errnop) *h_errnop = 0;
	return 0;
}

int gethostbyname_r(const char *name, struct hostent *ret, char *buf, size_t buflen,
                    struct hostent **res, int *h_errnop)
{
	struct addrinfo hints;
	memset(&hints, 0, sizeof(hints));
	hints.ai_family = AF_INET;
	hints.ai_socktype = SOCK_STREAM;
	struct addrinfo *ai = NULL;
	int gai = getaddrinfo(name, NULL, &hints, &ai);
	if (gai != 0 || !ai) {
		*res = NULL;
		if (h_errnop) *h_errnop = HOST_NOT_FOUND;
		return ENOENT;
	}
	unsigned char addrs[16 * 4];
	size_t n = 0;
	const char *cname = name;
	for (struct addrinfo *p = ai; p && n < 16u; p = p->ai_next) {
		if (p->ai_family == AF_INET && p->ai_addr && p->ai_addrlen >= sizeof(struct sockaddr_in)) {
			struct sockaddr_in sin;
			memcpy(&sin, p->ai_addr, sizeof(sin));
			memcpy(addrs + n * 4u, &sin.sin_addr, 4u);
			if (n == 0 && p->ai_canonname && p->ai_canonname[0])
				cname = p->ai_canonname;
			n++;
		}
	}
	if (n == 0) {
		freeaddrinfo(ai);
		*res = NULL;
		if (h_errnop) *h_errnop = HOST_NOT_FOUND;
		return ENOENT;
	}
	int rc = pack_hostent(cname, AF_INET, 4u, addrs, n, ret, buf, buflen, res, h_errnop);
	freeaddrinfo(ai);
	return rc;
}

int gethostbyaddr_r(const void *addr, socklen_t len, int type,
                    struct hostent *ret, char *buf, size_t buflen,
                    struct hostent **res, int *h_errnop)
{
	char host[256];
	host[0] = '\0';
	int rc_ni = -1;
	if (type == AF_INET && len == 4u) {
		struct sockaddr_in sin;
		memset(&sin, 0, sizeof(sin));
		sin.sin_family = AF_INET;
		memcpy(&sin.sin_addr, addr, 4u);
		rc_ni = getnameinfo((const struct sockaddr *)&sin, (socklen_t)sizeof(sin),
		                    host, (socklen_t)sizeof(host), NULL, 0, 0);
	} else if (type == AF_INET6 && len == 16u) {
		struct sockaddr_in6 sin6;
		memset(&sin6, 0, sizeof(sin6));
		sin6.sin6_family = AF_INET6;
		memcpy(&sin6.sin6_addr, addr, 16u);
		rc_ni = getnameinfo((const struct sockaddr *)&sin6, (socklen_t)sizeof(sin6),
		                    host, (socklen_t)sizeof(host), NULL, 0, 0);
	}
	if (rc_ni != 0 || host[0] == '\0') {
		*res = NULL;
		if (h_errnop) *h_errnop = HOST_NOT_FOUND;
		return ENOENT;
	}
	return pack_hostent(host, type, (size_t)len, (const unsigned char *)addr, 1u,
	                    ret, buf, buflen, res, h_errnop);
}

static struct hostent g_static_he;
static char g_static_he_buf[1024];

struct hostent *gethostbyname(const char *name)
{
	struct hostent *res = NULL;
	int herr = 0;
	if (gethostbyname_r(name, &g_static_he, g_static_he_buf, sizeof(g_static_he_buf), &res, &herr) != 0)
		return NULL;
	return res;
}

struct hostent *gethostbyaddr(const void *addr, socklen_t len, int type)
{
	struct hostent *res = NULL;
	int herr = 0;
	if (gethostbyaddr_r(addr, len, type, &g_static_he, g_static_he_buf, sizeof(g_static_he_buf), &res, &herr) != 0)
		return NULL;
	return res;
}

static int pack_servent(const char *sname, const char *sproto, int port,
                        struct servent *ret, char *buf, size_t buflen,
                        struct servent **res)
{
	size_t pad = buf ? align8_pad(buf) : 0;
	size_t aliases_off = pad;
	size_t name_off = aliases_off + sizeof(char *);
	size_t nlen = strlen(sname);
	size_t proto_off = name_off + nlen + 1u;
	size_t plen = strlen(sproto);
	size_t needed = proto_off + plen + 1u;
	if (!buf || needed > buflen) {
		*res = NULL;
		return ERANGE;
	}
	char **aliases = (char **)(buf + aliases_off);
	aliases[0] = NULL;
	char *ndst = buf + name_off;
	memcpy(ndst, sname, nlen + 1u);
	char *pdst = buf + proto_off;
	memcpy(pdst, sproto, plen + 1u);
	ret->s_name = ndst;
	ret->s_aliases = aliases;
	ret->s_port = port;
	ret->s_proto = pdst;
	*res = ret;
	return 0;
}

int getservbyname_r(const char *name, const char *proto,
                    struct servent *ret, char *buf, size_t buflen,
                    struct servent **res)
{
	const char *pstr = proto ? proto : "tcp";
	struct addrinfo hints;
	memset(&hints, 0, sizeof(hints));
	hints.ai_family = AF_INET;
	hints.ai_socktype = (strcmp(pstr, "udp") == 0) ? SOCK_DGRAM : SOCK_STREAM;
	struct addrinfo *ai = NULL;
	if (getaddrinfo(NULL, name, &hints, &ai) != 0 || !ai ||
	    !ai->ai_addr || ai->ai_addrlen < sizeof(struct sockaddr_in)) {
		if (ai) freeaddrinfo(ai);
		*res = NULL;
		return ENOENT;
	}
	struct sockaddr_in sin;
	memcpy(&sin, ai->ai_addr, sizeof(sin));
	int port = (int)(uint16_t)sin.sin_port;
	freeaddrinfo(ai);
	return pack_servent(name, pstr, port, ret, buf, buflen, res);
}

int getservbyport_r(int port, const char *proto,
                    struct servent *ret, char *buf, size_t buflen,
                    struct servent **res)
{
	const char *pstr = proto ? proto : "tcp";
	struct sockaddr_in sin;
	memset(&sin, 0, sizeof(sin));
	sin.sin_family = AF_INET;
	sin.sin_port = (in_port_t)(uint16_t)port;
	char serv[64];
	serv[0] = '\0';
	int flags = (strcmp(pstr, "udp") == 0) ? NI_DGRAM : 0;
	if (getnameinfo((const struct sockaddr *)&sin, (socklen_t)sizeof(sin),
	                NULL, 0, serv, (socklen_t)sizeof(serv), flags) != 0 || serv[0] == '\0') {
		*res = NULL;
		return ENOENT;
	}
	return pack_servent(serv, pstr, port, ret, buf, buflen, res);
}

static struct servent g_static_se;
static char g_static_se_buf[512];

struct servent *getservbyname(const char *name, const char *proto)
{
	struct servent *res = NULL;
	if (getservbyname_r(name, proto, &g_static_se, g_static_se_buf, sizeof(g_static_se_buf), &res) != 0)
		return NULL;
	return res;
}

struct servent *getservbyport(int port, const char *proto)
{
	struct servent *res = NULL;
	if (getservbyport_r(port, proto, &g_static_se, g_static_se_buf, sizeof(g_static_se_buf), &res) != 0)
		return NULL;
	return res;
}
