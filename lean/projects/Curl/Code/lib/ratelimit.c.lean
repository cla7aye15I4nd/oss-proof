import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Curl.Lib.Ratelimit

open C99

c_tu_begin sourceTU "lib/ratelimit.c"


c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef long __time_t;

c_typedef unsigned long size_t;

c_typedef __time_t time_t;

c_typedef __int64_t int64_t;

c_typedef __uint64_t uint64_t;

c_typedef long curl_off_t;

c_typedef unsigned int curl_bit;

c_pp "static void Wcurl_multi_setopt_err_long(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_multi_setopt_err_long(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_multi_setopt_err_curl_off_t(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_multi_setopt_err_curl_off_t(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_multi_setopt_err_cb_data(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_multi_setopt_err_cb_data(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_multi_setopt_err_charpp(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_multi_setopt_err_charpp(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_multi_setopt_err_pushcb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_multi_setopt_err_pushcb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_multi_setopt_err_notifycb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_multi_setopt_err_notifycb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_multi_setopt_err_socketcb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_multi_setopt_err_socketcb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_multi_setopt_err_timercb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_multi_setopt_err_timercb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_long(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_long(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_curl_off_t(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_curl_off_t(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_string(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_string(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_write_callback(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_write_callback(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_resolver_start_callback(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_resolver_start_callback(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_read_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_read_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_ioctl_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_ioctl_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_sockopt_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_sockopt_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_opensocket_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_opensocket_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_progress_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_progress_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_xferinfo_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_xferinfo_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_debug_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_debug_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_ssl_ctx_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_ssl_ctx_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_conv_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_conv_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_seek_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_seek_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_cb_data(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_cb_data(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_chunk_bgn_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_chunk_bgn_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_chunk_end_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_chunk_end_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_close_socket_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_close_socket_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_fnmatch_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_fnmatch_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_hstsread_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_hstsread_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_hstswrite_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_hstswrite_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_ssh_key_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_ssh_key_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_ssh_hostkey_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_ssh_hostkey_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_interleave_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_interleave_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_prereq_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_prereq_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_trailer_cb(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_trailer_cb(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_error_buffer(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_error_buffer(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_curlu(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_curlu(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_curl(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_curl(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_FILE(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_FILE(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_postfields(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_postfields(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_curl_httpost(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_curl_httpost(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_curl_mimepost(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_curl_mimepost(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_curl_slist(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_curl_slist(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_setopt_err_CURLSH(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_setopt_err_CURLSH(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_getinfo_err_string(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_getinfo_err_string(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_getinfo_err_long(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_getinfo_err_long(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_getinfo_err_double(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_getinfo_err_double(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_getinfo_err_curl_slist(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_getinfo_err_curl_slist(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_getinfo_err_curl_tlssessioninfo(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_getinfo_err_curl_tlssessioninfo(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_getinfo_err_curl_certinfo(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_getinfo_err_curl_certinfo(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_getinfo_err_curl_socket(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_getinfo_err_curl_socket(void) {
  __asm__("" :  : );
}

c_pp "static void Wcurl_easy_getinfo_err_curl_off_t(void) __attribute__((noinline));"
c_pp "__attribute__((unused))"
c_fn static void Wcurl_easy_getinfo_err_curl_off_t(void) {
  __asm__("" :  : );
}

c_typedef curl_off_t timediff_t;

c_struct curltime {
  time_t tv_sec;
  int tv_usec;
};

c_proto void curlx_pnow(struct curltime * pnow);

c_proto timediff_t curlx_ptimediff_us(const struct curltime * newer, const struct curltime * older);

c_struct Curl_rlimit {
  int64_t rate_per_sec;
  int64_t burst_per_sec;
  int64_t rate_per_step;
  int64_t burst_per_step;
  timediff_t step_us;
  int64_t tokens;
  timediff_t spare_us;
  struct curltime ts;
  curl_bit blocked : 1;
};

c_proto void Curl_rlimit_change(struct Curl_rlimit * r, int64_t rate_per_sec, int64_t burst_per_sec);

c_proto void Curl_rlimit_start(struct Curl_rlimit * r, const struct curltime * pts, int64_t total_tokens);

c_proto timediff_t Curl_rlimit_wait_ms(struct Curl_rlimit * r, const struct curltime * pts);

c_proto timediff_t Curl_rlimit_next_step_ms(struct Curl_rlimit * r, const struct curltime * pts);

c_proto _Bool Curl_rlimit_active(struct Curl_rlimit * r);

c_proto _Bool Curl_rlimit_is_blocked(struct Curl_rlimit * r);

c_proto int64_t Curl_rlimit_per_step(struct Curl_rlimit * r);

c_proto int64_t Curl_rlimit_avail(struct Curl_rlimit * r, const struct curltime * pts);

c_proto void Curl_rlimit_drain(struct Curl_rlimit * r, size_t tokens, const struct curltime * pts);

c_proto void Curl_rlimit_block(struct Curl_rlimit * r, _Bool activate, const struct curltime * pts);

c_fn static void rlimit_update(struct Curl_rlimit * r, const struct curltime * pts) {
  timediff_t elapsed_us;
  timediff_t elapsed_steps;
  int64_t token_gain;
  do {
  } while (0);
  if ((r->ts.tv_sec == pts->tv_sec) && (r->ts.tv_usec == pts->tv_usec))
    return;
  elapsed_us = curlx_ptimediff_us(pts, &r->ts);
  if (elapsed_us < 0) {
    do {
    } while (0);
    return;
  }
  if (elapsed_us > ((9223372036854775807L) - r->spare_us))
    elapsed_us = (9223372036854775807L);
  else
    elapsed_us += r->spare_us;
  if (elapsed_us < r->step_us)
    return;
  r->ts = *pts;
  elapsed_steps = elapsed_us / r->step_us;
  r->spare_us = elapsed_us % r->step_us;
  if (r->rate_per_step > ((9223372036854775807L) / elapsed_steps))
    token_gain = (9223372036854775807L);
  else {
    token_gain = r->rate_per_step * elapsed_steps;
  }
  if (((9223372036854775807L) - token_gain) > r->tokens)
    r->tokens += token_gain;
  else
    r->tokens = (9223372036854775807L);
  if (r->burst_per_step && (r->tokens > r->burst_per_step)) {
    r->tokens = r->burst_per_step;
  }
}

c_fn static void rlimit_tune_steps(struct Curl_rlimit * r, int64_t tokens_total) {
  int64_t tokens_last;
  int64_t tokens_main;
  int64_t msteps;
  if (!r->rate_per_step || (tokens_total <= 1) || (tokens_total > ((9223372036854775807L) / 1000)))
    return;
  tokens_last = tokens_total / 100;
  if (!tokens_last)
    tokens_last = 1;
  else
    if (tokens_last > (4 * 1024))
      tokens_last = (4 * 1024);
  do {
  } while (0);
  tokens_main = tokens_total - tokens_last;
  do {
  } while (0);
  do {
  } while (0);
  msteps = (tokens_main * 1000 / r->rate_per_step);
  if (msteps < 2) {
    return;
  } else
    if (msteps < 1000) {
      r->step_us = (timediff_t)msteps * 1000;
      r->rate_per_step = tokens_main;
      r->tokens = r->rate_per_step;
    } else {
      curl_off_t ms_unaccounted = (msteps % 1000);
      curl_off_t mstep_inc = (ms_unaccounted / (msteps / 1000));
      if (mstep_inc) {
        curl_off_t rate_inc = (r->rate_per_step > ((9223372036854775807L) / mstep_inc)) ? ((r->rate_per_step / 1000) * mstep_inc) : ((r->rate_per_step * mstep_inc) / 1000);
        if (rate_inc) {
          r->step_us = 1000000 + ((timediff_t)mstep_inc * 1000);
          if (rate_inc > ((9223372036854775807L) - r->rate_per_step))
            r->rate_per_step = (9223372036854775807L);
          else
            r->rate_per_step += rate_inc;
          r->tokens = r->rate_per_step;
          if (r->burst_per_step) {
            curl_off_t burst_inc = (r->burst_per_step > ((9223372036854775807L) / mstep_inc)) ? ((r->burst_per_step / 1000) * mstep_inc) : ((r->burst_per_step * mstep_inc) / 1000);
            if (burst_inc > ((9223372036854775807L) - r->burst_per_step))
              r->burst_per_step = (9223372036854775807L);
            else
              if (burst_inc)
                r->burst_per_step += burst_inc;
          }
        }
      }
    }
}

c_fn void Curl_rlimit_change(struct Curl_rlimit * r, int64_t rate_per_sec, int64_t burst_per_sec) {
  do {
  } while (0);
  do {
  } while (0);
  r->rate_per_step = r->rate_per_sec = rate_per_sec;
  r->burst_per_step = r->burst_per_sec = burst_per_sec;
  r->step_us = 1000000;
  r->spare_us = 0;
  if (r->tokens > r->rate_per_step)
    r->tokens = r->rate_per_step;
}

c_fn void Curl_rlimit_start(struct Curl_rlimit * r, const struct curltime * pts, int64_t total_tokens) {
  r->rate_per_step = r->rate_per_sec;
  r->burst_per_step = r->burst_per_sec;
  r->step_us = 1000000;
  r->spare_us = 0;
  r->tokens = r->rate_per_step;
  r->ts = *pts;
  rlimit_tune_steps(r, total_tokens);
}

c_fn int64_t Curl_rlimit_per_step(struct Curl_rlimit * r) {
  return r->rate_per_step;
}

c_fn _Bool Curl_rlimit_active(struct Curl_rlimit * r) {
  return (r->rate_per_step > 0) || r->blocked;
}

c_fn _Bool Curl_rlimit_is_blocked(struct Curl_rlimit * r) {
  return (_Bool)r->blocked;
}

c_fn int64_t Curl_rlimit_avail(struct Curl_rlimit * r, const struct curltime * pts) {
  struct curltime ts;
  if (r->blocked)
    return 0;
  else
    if (r->rate_per_step) {
      if (!pts) {
        curlx_pnow(&ts);
        pts = &ts;
      }
      rlimit_update(r, pts);
      return r->tokens;
    } else
      return (9223372036854775807L);
}

c_fn void Curl_rlimit_drain(struct Curl_rlimit * r, size_t tokens, const struct curltime * pts) {
  struct curltime ts;
  if (r->blocked || !r->rate_per_step)
    return;
  if (!pts) {
    curlx_pnow(&ts);
    pts = &ts;
  }
  rlimit_update(r, pts);
  if (tokens > (9223372036854775807L)) {
    r->tokens = (9223372036854775807L);
  } else {
    int64_t val = (int64_t)tokens;
    if (((-9223372036854775807L - 1) + val) < r->tokens)
      r->tokens -= val;
    else
      r->tokens = (-9223372036854775807L - 1);
  }
}

c_fn timediff_t Curl_rlimit_wait_ms(struct Curl_rlimit * r, const struct curltime * pts) {
  timediff_t wait_us;
  timediff_t elapsed_us;
  if (r->blocked || !r->rate_per_step)
    return 0;
  rlimit_update(r, pts);
  if (r->tokens > 0)
    return 0;
  wait_us = r->step_us - r->spare_us;
  if (r->tokens < 0) {
    uint64_t debt = (uint64_t)0 - (uint64_t)r->tokens;
    uint64_t rate = (uint64_t)r->rate_per_step;
    uint64_t step = (uint64_t)r->step_us;
    uint64_t debt_steps = debt / rate;
    uint64_t extra_us;
    if (debt_steps >= ((uint64_t)(9223372036854775807L) / step)) {
      extra_us = (uint64_t)(9223372036854775807L);
    } else {
      uint64_t debt_pct = (debt > ((18446744073709551615UL) / 100)) ? (debt_steps * 100) : ((debt * 100) / rate);
      if (debt_pct > ((18446744073709551615UL) / step))
        extra_us = (uint64_t)(9223372036854775807L);
      else
        extra_us = (step * debt_pct) / 100;
    }
    if (extra_us >= (uint64_t)((9223372036854775807L) - wait_us))
      wait_us = (9223372036854775807L);
    else
      wait_us += (timediff_t)extra_us;
  }
  elapsed_us = curlx_ptimediff_us(pts, &r->ts);
  if (elapsed_us >= wait_us)
    return 0;
  if (elapsed_us > 0)
    wait_us -= elapsed_us;
  else
    if (elapsed_us < (wait_us - (9223372036854775807L)))
      wait_us = (9223372036854775807L);
    else
      wait_us -= elapsed_us;
  if (wait_us > ((9223372036854775807L) - 999))
    return (9223372036854775807L) / 1000;
  return (wait_us + 999) / 1000;
}

c_fn timediff_t Curl_rlimit_next_step_ms(struct Curl_rlimit * r, const struct curltime * pts) {
  if (!r->blocked && r->rate_per_step) {
    timediff_t elapsed_us;
    timediff_t next_us;
    elapsed_us = curlx_ptimediff_us(pts, &r->ts);
    if (elapsed_us > ((9223372036854775807L) - r->spare_us))
      elapsed_us = (9223372036854775807L);
    else
      elapsed_us += r->spare_us;
    if (r->step_us > elapsed_us) {
      if ((elapsed_us < 0) && (elapsed_us < (r->step_us - (9223372036854775807L))))
        next_us = (9223372036854775807L);
      else
        next_us = r->step_us - elapsed_us;
      if (next_us > ((9223372036854775807L) - 999))
        return (9223372036854775807L) / 1000;
      return (next_us + 999) / 1000;
    }
  }
  return 0;
}

c_fn void Curl_rlimit_block(struct Curl_rlimit * r, _Bool activate, const struct curltime * pts) {
  if (!activate == !r->blocked)
    return;
  r->ts = *pts;
  r->blocked = activate;
  if (!r->blocked) {
    Curl_rlimit_start(r, pts, -1);
  } else {
    r->tokens = 0;
  }
}

c_tu_end sourceTU

end Curl.Lib.Ratelimit
