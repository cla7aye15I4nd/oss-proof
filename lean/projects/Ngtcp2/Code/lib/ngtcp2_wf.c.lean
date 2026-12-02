import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Ngtcp2.Wf

open C99

c_tu_begin sourceTU "lib/ngtcp2_wf.c"

c_typedef unsigned long __uint64_t;

c_typedef __uint64_t uint64_t;

c_struct ngtcp2_wf_sample {
  uint64_t value;
  uint64_t ts;
};

c_typedef struct ngtcp2_wf_sample ngtcp2_wf_sample;

c_struct ngtcp2_wf {
  uint64_t win;
  ngtcp2_wf_sample samples[3];
};

c_typedef struct ngtcp2_wf ngtcp2_wf;

c_proto void ngtcp2_wf_init(ngtcp2_wf * wf, uint64_t win);

c_proto void ngtcp2_wf_update(ngtcp2_wf * wf, uint64_t value, uint64_t ts);

c_proto uint64_t ngtcp2_wf_get_best(const ngtcp2_wf * wf);

c_fn void ngtcp2_wf_init(ngtcp2_wf * wf, uint64_t win) {
  *wf = (ngtcp2_wf){ win, { 0 } };
}

c_fn void ngtcp2_wf_update(ngtcp2_wf * wf, uint64_t value, uint64_t ts) {
  ngtcp2_wf_sample s = { value, ts };
  if (wf->samples[0].value <= value || ts - wf->samples[2].ts > wf->win) {
    wf->samples[0] = wf->samples[1] = wf->samples[2] = s;
    return;
  }
  if (wf->samples[1].value <= value) {
    wf->samples[1] = wf->samples[2] = s;
  } else
    if (wf->samples[2].value <= value) {
      wf->samples[2] = s;
    }
  if (ts - wf->samples[1].ts > wf->win) {
    wf->samples[0] = wf->samples[2];
    wf->samples[1] = wf->samples[2] = s;
    return;
  }
  if (ts - wf->samples[0].ts > wf->win) {
    wf->samples[0] = wf->samples[1];
    wf->samples[1] = wf->samples[2];
    wf->samples[2] = s;
    return;
  }
  if (wf->samples[0].value == wf->samples[1].value && ts - wf->samples[0].ts > wf->win / 4) {
    wf->samples[1] = wf->samples[2] = s;
    return;
  }
  if (wf->samples[1].value == wf->samples[2].value && ts - wf->samples[0].ts > wf->win / 2) {
    wf->samples[2] = s;
  }
}

c_fn uint64_t ngtcp2_wf_get_best(const ngtcp2_wf * wf) {
  return wf->samples[0].value;
}

c_tu_end sourceTU

end Ngtcp2.Wf
