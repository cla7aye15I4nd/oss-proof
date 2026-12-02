import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Crypto.CoreNames

open C99

c_tu_begin sourceTU "crypto/core_names.c"

c_typedef unsigned long uintptr_t;

c_global static const char ossl_parameter_names_storage[4130] = {
  'r', 's', 'a', '-', 's', 'i', 'g', 'n',
  '-', 'x', '9', '3', '1', '-', 'p', 'a',
  'd', '-', 'd', 'i', 's', 'a', 'b', 'l',
  'e', 'd', '\x00', 'p', 'b', 'k', 'd', 'f',
  '2', '-', 'l', 'o', 'w', 'e', 'r', '-',
  'b', 'o', 'u', 'n', 'd', '-', 'c', 'h',
  'e', 'c', 'k', '\x00', 'r', 's', 'a', '-',
  'p', 'k', 'c', 's', '1', '5', '-', 'p',
  'a', 'd', '-', 'd', 'i', 's', 'a', 'b',
  'l', 'e', 'd', '\x00', 't', 'l', 's', '-',
  'g', 'r', 'o', 'u', 'p', '-', 'n', 'a',
  'm', 'e', '-', 'i', 'n', 't', 'e', 'r',
  'n', 'a', 'l', '\x00', 'u', 's', 'e', '_',
  'd', 'e', 'r', 'i', 'v', 'a', 't', 'i',
  'o', 'n', '_', 'f', 'u', 'n', 'c', 't',
  'i', 'o', 'n', '\x00', 't', 'l', 's', '-',
  'n', 'e', 'g', 'o', 't', 'i', 'a', 't',
  'e', 'd', '-', 'v', 'e', 'r', 's', 'i',
  'o', 'n', '\x00', 't', 'l', 's', '-', 's',
  'i', 'g', 'a', 'l', 'g', '-', 'k', 'e',
  'y', 't', 'y', 'p', 'e', '-', 'o', 'i',
  'd', '\x00', 'm', 'l', '-', 'k', 'e', 'm',
  '.', 'i', 'm', 'p', 'o', 'r', 't', '_',
  'p', 'c', 't', '_', 't', 'y', 'p', 'e',
  '\x00', 's', 'i', 'g', 'n', 'a', 't', 'u',
  'r', 'e', '-', 'd', 'i', 'g', 'e', 's',
  't', '-', 'c', 'h', 'e', 'c', 'k', '\x00',
  't', 'l', 's', '1', '3', '-', 'k', 'd',
  'f', '-', 'd', 'i', 'g', 'e', 's', 't',
  '-', 'c', 'h', 'e', 'c', 'k', '\x00', 't',
  'l', 's', '-', 's', 'i', 'g', 'a', 'l',
  'g', '-', 'c', 'o', 'd', 'e', '-', 'p',
  'o', 'i', 'n', 't', '\x00', 'p', 'r', 'e',
  'd', 'i', 'c', 't', 'i', 'o', 'n', '_',
  'r', 'e', 's', 'i', 's', 't', 'a', 'n',
  'c', 'e', '\x00', 'd', 'e', 'c', 'o', 'd',
  'e', 'd', '-', 'f', 'r', 'o', 'm', '-',
  'e', 'x', 'p', 'l', 'i', 'c', 'i', 't',
  '\x00', 'm', 'l', '-', 'd', 's', 'a', '.',
  'o', 'u', 't', 'p', 'u', 't', '_', 'f',
  'o', 'r', 'm', 'a', 't', 's', '\x00', 'm',
  'l', '-', 'k', 'e', 'm', '.', 'o', 'u',
  't', 'p', 'u', 't', '_', 'f', 'o', 'r',
  'm', 'a', 't', 's', '\x00', 'r', 's', 'a',
  '-', 'p', 's', 's', '-', 's', 'a', 'l',
  't', 'l', 'e', 'n', '-', 'c', 'h', 'e',
  'c', 'k', '\x00', 't', 'd', 'e', 's', '-',
  'e', 'n', 'c', 'r', 'y', 'p', 't', '-',
  'd', 'i', 's', 'a', 'b', 'l', 'e', 'd',
  '\x00', 't', 'l', 's', '1', '-', 'p', 'r',
  'f', '-', 'd', 'i', 'g', 'e', 's', 't',
  '-', 'c', 'h', 'e', 'c', 'k', '\x00', 's',
  'k', 'e', 'y', '-', 'a', 'l', 'g', 'o',
  'r', 'i', 't', 'h', 'm', '-', 'p', 'a',
  'r', 'a', 'm', 's', '\x00', 't', 'l', 's',
  '-', 's', 'i', 'g', 'a', 'l', 'g', '-',
  'h', 'a', 's', 'h', '-', 'n', 'a', 'm',
  'e', '\x00', 't', 'l', 's', '-', 's', 'i',
  'g', 'a', 'l', 'g', '-', 'i', 'a', 'n',
  'a', '-', 'n', 'a', 'm', 'e', '\x00', 't',
  'l', 's', '1', 'm', 'u', 'l', 't', 'i',
  '_', 'a', 'a', 'd', 'p', 'a', 'c', 'k',
  'l', 'e', 'n', '\x00', 't', 'l', 's', '1',
  'm', 'u', 'l', 't', 'i', '_', 'i', 'n',
  't', 'e', 'r', 'l', 'e', 'a', 'v', 'e',
  '\x00', 't', 'l', 's', '1', 'm', 'u', 'l',
  't', 'i', '_', 'm', 'a', 'x', 's', 'n',
  'd', 'f', 'r', 'a', 'g', '\x00', 'r', 'e',
  's', 'e', 'e', 'd', '_', 't', 'i', 'm',
  'e', '_', 'i', 'n', 't', 'e', 'r', 'v',
  'a', 'l', '\x00', 'm', 'l', '-', 'd', 's',
  'a', '.', 'i', 'n', 'p', 'u', 't', '_',
  'f', 'o', 'r', 'm', 'a', 't', 's', '\x00',
  'm', 'l', '-', 'k', 'e', 'm', '.', 'i',
  'n', 'p', 'u', 't', '_', 'f', 'o', 'r',
  'm', 'a', 't', 's', '\x00', 'x', '9', '6',
  '3', 'k', 'd', 'f', '-', 'd', 'i', 'g',
  'e', 's', 't', '-', 'c', 'h', 'e', 'c',
  'k', '\x00', 'a', 'l', 'g', 'o', 'r', 'i',
  't', 'h', 'm', '-', 'i', 'd', '-', 'p',
  'a', 'r', 'a', 'm', 's', '\x00', 't', 'l',
  's', '-', 's', 'i', 'g', 'a', 'l', 'g',
  '-', 'h', 'a', 's', 'h', '-', 'o', 'i',
  'd', '\x00', 't', 'l', 's', '-', 's', 'i',
  'g', 'a', 'l', 'g', '-', 's', 'e', 'c',
  '-', 'b', 'i', 't', 's', '\x00', 't', 'l',
  's', '-', 's', 'i', 'g', 'a', 'l', 'g',
  '-', 's', 'i', 'g', '-', 'n', 'a', 'm',
  'e', '\x00', 'e', 'c', 'd', 'h', '-', 'c',
  'o', 'f', 'a', 'c', 't', 'o', 'r', '-',
  'c', 'h', 'e', 'c', 'k', '\x00', 's', 'a',
  'f', 'e', 'p', 'r', 'i', 'm', 'e', '-',
  'g', 'e', 'n', 'e', 'r', 'a', 't', 'o',
  'r', '\x00', 's', 's', 'h', 'k', 'd', 'f',
  '-', 'd', 'i', 'g', 'e', 's', 't', '-',
  'c', 'h', 'e', 'c', 'k', '\x00', 't', 'l',
  's', '1', '3', '-', 'k', 'd', 'f', '-',
  'k', 'e', 'y', '-', 'c', 'h', 'e', 'c',
  'k', '\x00', 's', 'i', 'g', 'n', '-', 'x',
  '9', '3', '1', '-', 'p', 'a', 'd', '-',
  'c', 'h', 'e', 'c', 'k', '\x00', 'i', 'm',
  'p', 'l', 'i', 'c', 'i', 't', '-', 'r',
  'e', 'j', 'e', 'c', 't', 'i', 'o', 'n',
  '\x00', 't', 'l', 's', '-', 'c', 'l', 'i',
  'e', 'n', 't', '-', 'v', 'e', 'r', 's',
  'i', 'o', 'n', '\x00', 't', 'l', 's', '-',
  'g', 'r', 'o', 'u', 'p', '-', 's', 'e',
  'c', '-', 'b', 'i', 't', 's', '\x00', 't',
  'l', 's', '-', 's', 'i', 'g', 'a', 'l',
  'g', '-', 'k', 'e', 'y', 't', 'y', 'p',
  'e', '\x00', 't', 'l', 's', '-', 's', 'i',
  'g', 'a', 'l', 'g', '-', 's', 'i', 'g',
  '-', 'o', 'i', 'd', '\x00', 't', 'l', 's',
  '1', 'm', 'u', 'l', 't', 'i', '_', 'm',
  'a', 'x', 'b', 'u', 'f', 's', 'z', '\x00',
  'e', 'c', 'd', 'h', '-', 'c', 'o', 'f',
  'a', 'c', 't', 'o', 'r', '-', 'm', 'o',
  'd', 'e', '\x00', 'm', 'l', '-', 'd', 's',
  'a', '.', 'p', 'r', 'e', 'f', 'e', 'r',
  '_', 's', 'e', 'e', 'd', '\x00', 'm', 'l',
  '-', 'd', 's', 'a', '.', 'r', 'e', 't',
  'a', 'i', 'n', '_', 's', 'e', 'e', 'd',
  '\x00', 'm', 'l', '-', 'k', 'e', 'm', '.',
  'p', 'r', 'e', 'f', 'e', 'r', '_', 's',
  'e', 'e', 'd', '\x00', 'm', 'l', '-', 'k',
  'e', 'm', '.', 'r', 'e', 't', 'a', 'i',
  'n', '_', 's', 'e', 'e', 'd', '\x00', 'r',
  's', 'a', '-', 'd', 'e', 'r', 'i', 'v',
  'e', '-', 'f', 'r', 'o', 'm', '-', 'p',
  'q', '\x00', 's', 's', 'k', 'd', 'f', '-',
  'd', 'i', 'g', 'e', 's', 't', '-', 'c',
  'h', 'e', 'c', 'k', '\x00', 't', 'l', 's',
  '1', '-', 'p', 'r', 'f', '-', 'e', 'm',
  's', '-', 'c', 'h', 'e', 'c', 'k', '\x00',
  't', 'l', 's', '1', '-', 'p', 'r', 'f',
  '-', 'k', 'e', 'y', '-', 'c', 'h', 'e',
  'c', 'k', '\x00', 's', 'k', 'e', 'y', '-',
  'a', 'l', 'g', 'o', 'r', 'i', 't', 'h',
  'm', '-', 'o', 'i', 'd', '\x00', 's', 'e',
  'c', 'u', 'r', 'i', 't', 'y', '-', 'c',
  'a', 't', 'e', 'g', 'o', 'r', 'y', '\x00',
  'c', 'l', 'i', 'e', 'n', 't', '_', 'c',
  'i', 'p', 'h', 'e', 'r', '_', 'k', 'e',
  'y', '\x00', 's', 'e', 'r', 'v', 'e', 'r',
  '_', 'c', 'i', 'p', 'h', 'e', 'r', '_',
  'k', 'e', 'y', '\x00', 'u', 's', 'e', '-',
  'c', 'o', 'f', 'a', 'c', 't', 'o', 'r',
  '-', 'f', 'l', 'a', 'g', '\x00', 'd', 's',
  'a', '-', 's', 'i', 'g', 'n', '-', 'd',
  'i', 's', 'a', 'b', 'l', 'e', 'd', '\x00',
  'x', '9', '4', '2', 'k', 'd', 'f', '-',
  'k', 'e', 'y', '-', 'c', 'h', 'e', 'c',
  'k', '\x00', 'x', '9', '6', '3', 'k', 'd',
  'f', '-', 'k', 'e', 'y', '-', 'c', 'h',
  'e', 'c', 'k', '\x00', 'a', 'd', 'd', 'i',
  't', 'i', 'o', 'n', 'a', 'l', '-', 'r',
  'a', 'n', 'd', 'o', 'm', '\x00', 't', 'l',
  's', '-', 'g', 'r', 'o', 'u', 'p', '-',
  'i', 's', '-', 'k', 'e', 'm', '\x00', 'e',
  'n', 'c', 'r', 'y', 'p', 't', '-', 't',
  'h', 'e', 'n', '-', 'm', 'a', 'c', '\x00',
  't', 'l', 's', '1', 'm', 'u', 'l', 't',
  'i', '_', 'e', 'n', 'c', 'l', 'e', 'n',
  '\x00', 'd', 'o', 'm', 'a', 'i', 'n', '-',
  's', 'e', 'p', 'a', 'r', 'a', 't', 'o',
  'r', '\x00', 'e', 'n', 't', 'r', 'o', 'p',
  'y', '_', 'r', 'e', 'q', 'u', 'i', 'r',
  'e', 'd', '\x00', 'k', 'd', 'f', '-', 'd',
  'i', 'g', 'e', 's', 't', '-', 'p', 'r',
  'o', 'p', 's', '\x00', 'm', 'a', 'n', 'd',
  'a', 't', 'o', 'r', 'y', '-', 'd', 'i',
  'g', 'e', 's', 't', '\x00', 'r', 's', 'a',
  '-', 'c', 'o', 'e', 'f', 'f', 'i', 'c',
  'i', 'e', 'n', 't', '1', '\x00', 'r', 's',
  'a', '-', 'c', 'o', 'e', 'f', 'f', 'i',
  'c', 'i', 'e', 'n', 't', '2', '\x00', 'r',
  's', 'a', '-', 'c', 'o', 'e', 'f', 'f',
  'i', 'c', 'i', 'e', 'n', 't', '3', '\x00',
  'r', 's', 'a', '-', 'c', 'o', 'e', 'f',
  'f', 'i', 'c', 'i', 'e', 'n', 't', '4',
  '\x00', 'r', 's', 'a', '-', 'c', 'o', 'e',
  'f', 'f', 'i', 'c', 'i', 'e', 'n', 't',
  '5', '\x00', 'r', 's', 'a', '-', 'c', 'o',
  'e', 'f', 'f', 'i', 'c', 'i', 'e', 'n',
  't', '6', '\x00', 'r', 's', 'a', '-', 'c',
  'o', 'e', 'f', 'f', 'i', 'c', 'i', 'e',
  'n', 't', '7', '\x00', 'r', 's', 'a', '-',
  'c', 'o', 'e', 'f', 'f', 'i', 'c', 'i',
  'e', 'n', 't', '8', '\x00', 'r', 's', 'a',
  '-', 'c', 'o', 'e', 'f', 'f', 'i', 'c',
  'i', 'e', 'n', 't', '9', '\x00', 'd', 'r',
  'b', 'g', '-', 'n', 'o', '-', 't', 'r',
  'u', 'n', 'c', '-', 'm', 'd', '\x00', 's',
  's', 'h', 'k', 'd', 'f', '-', 'k', 'e',
  'y', '-', 'c', 'h', 'e', 'c', 'k', '\x00',
  'm', 'e', 's', 's', 'a', 'g', 'e', '-',
  'e', 'n', 'c', 'o', 'd', 'i', 'n', 'g',
  '\x00', 's', 'k', 'e', 'y', '-', 'l', 'o',
  'c', 'a', 'l', '-', 'k', 'e', 'y', 'i',
  'd', '\x00', 'm', 'g', 'f', '1', '-', 'p',
  'r', 'o', 'p', 'e', 'r', 't', 'i', 'e',
  's', '\x00', 't', 'l', 's', '-', 's', 'i',
  'g', 'a', 'l', 'g', '-', 'n', 'a', 'm',
  'e', '\x00', 't', 'l', 's', '1', 'm', 'u',
  'l', 't', 'i', '_', 'e', 'n', 'c', 'i',
  'n', '\x00', 'r', 'e', 's', 'e', 'e', 'd',
  '_', 'r', 'e', 'q', 'u', 'e', 's', 't',
  's', '\x00', 's', 'a', 'v', 'e', '-', 'p',
  'a', 'r', 'a', 'm', 'e', 't', 'e', 'r',
  's', '\x00', 'r', 'e', 'a', 'd', '_', 'b',
  'u', 'f', 'f', 'e', 'r', '_', 'l', 'e',
  'n', '\x00', 'e', 'n', 'c', 'o', 'd', 'e',
  'd', '-', 'p', 'u', 'b', '-', 'k', 'e',
  'y', '\x00', 'v', 'a', 'l', 'i', 'd', 'a',
  't', 'e', '-', 'l', 'e', 'g', 'a', 'c',
  'y', '\x00', 'r', 's', 'a', '-', 'c', 'o',
  'e', 'f', 'f', 'i', 'c', 'i', 'e', 'n',
  't', '\x00', 'm', 'o', 'd', 'u', 'l', 'e',
  '-', 'f', 'i', 'l', 'e', 'n', 'a', 'm',
  'e', '\x00', 'o', 'p', 'e', 'n', 's', 's',
  'l', '-', 'v', 'e', 'r', 's', 'i', 'o',
  'n', '\x00', 'k', 'b', 'k', 'd', 'f', '-',
  'k', 'e', 'y', '-', 'c', 'h', 'e', 'c',
  'k', '\x00', 's', 'e', 'c', 'u', 'r', 'i',
  't', 'y', '-', 'c', 'h', 'e', 'c', 'k',
  's', '\x00', 's', 's', 'k', 'd', 'f', '-',
  'k', 'e', 'y', '-', 'c', 'h', 'e', 'c',
  'k', '\x00', 'f', 'i', 'p', 's', '-', 'i',
  'n', 'd', 'i', 'c', 'a', 't', 'o', 'r',
  '\x00', 't', 'l', 's', '-', 'g', 'r', 'o',
  'u', 'p', '-', 'n', 'a', 'm', 'e', '\x00',
  't', 'l', 's', '-', 's', 'i', 'g', 'a',
  'l', 'g', '-', 'o', 'i', 'd', '\x00', 'c',
  'o', 'n', 't', 'e', 'x', 't', '-', 's',
  't', 'r', 'i', 'n', 'g', '\x00', 'm', 'a',
  'x', '_', 'e', 'n', 't', 'r', 'o', 'p',
  'y', 'l', 'e', 'n', '\x00', 'm', 'i', 'n',
  '_', 'e', 'n', 't', 'r', 'o', 'p', 'y',
  'l', 'e', 'n', '\x00', 'r', 'e', 's', 'e',
  'e', 'd', '_', 'c', 'o', 'u', 'n', 't',
  'e', 'r', '\x00', 'c', 'i', 'p', 'h', 'e',
  'r', '_', 'k', 'e', 'y', '_', 'l', 'e',
  'n', '\x00', 'c', 'l', 'i', 'e', 'n', 't',
  '_', 'M', 'A', 'C', '_', 'k', 'e', 'y',
  '\x00', 's', 'e', 'r', 'v', 'e', 'r', '_',
  'M', 'A', 'C', '_', 'k', 'e', 'y', '\x00',
  'm', 'a', 'x', '_', 'e', 'a', 'r', 'l',
  'y', '_', 'd', 'a', 't', 'a', '\x00', 'd',
  'i', 'g', 'e', 's', 't', '-', 'o', 'n',
  'e', 's', 'h', 'o', 't', '\x00', 'd', 'a',
  't', 'a', '-', 's', 't', 'r', 'u', 'c',
  't', 'u', 'r', 'e', '\x00', 'd', 'e', 'f',
  'a', 'u', 'l', 't', '-', 'd', 'i', 'g',
  'e', 's', 't', '\x00', 'i', 'n', 'c', 'l',
  'u', 'd', 'e', '-', 'p', 'u', 'b', 'l',
  'i', 'c', '\x00', 'r', 's', 'a', '-', 'e',
  'x', 'p', 'o', 'n', 'e', 'n', 't', '1',
  '0', '\x00', 'h', 'm', 'a', 'c', '-', 'k',
  'e', 'y', '-', 'c', 'h', 'e', 'c', 'k',
  '\x00', 'k', 'm', 'a', 'c', '-', 'k', 'e',
  'y', '-', 'c', 'h', 'e', 'c', 'k', '\x00',
  'v', 'e', 'r', 'i', 'f', 'y', '-', 'm',
  'e', 's', 's', 'a', 'g', 'e', '\x00', 't',
  'l', 's', '-', 'g', 'r', 'o', 'u', 'p',
  '-', 'a', 'l', 'g', '\x00', 'e', 'n', 'c',
  'r', 'y', 'p', 't', '-', 'c', 'h', 'e',
  'c', 'k', '\x00', 't', 'l', 's', '1', 'm',
  'u', 'l', 't', 'i', '_', 'a', 'a', 'd',
  '\x00', 't', 'l', 's', '1', 'm', 'u', 'l',
  't', 'i', '_', 'e', 'n', 'c', '\x00', 'c',
  'u', 's', 't', 'o', 'm', 'i', 'z', 'a',
  't', 'i', 'o', 'n', '\x00', 'f', 'u', 'n',
  'c', 't', 'i', 'o', 'n', '-', 'n', 'a',
  'm', 'e', '\x00', 'm', 'a', 'x', 'i', 'u',
  'm', '_', 'l', 'e', 'n', 'g', 't', 'h',
  '\x00', 'm', 'i', 'n', 'i', 'u', 'm', '_',
  'l', 'e', 'n', 'g', 't', 'h', '\x00', 'e',
  'n', 'c', 'r', 'y', 'p', 't', '-', 'l',
  'e', 'v', 'e', 'l', '\x00', 'u', 's', 'e',
  '-', 's', 'e', 'p', 'a', 'r', 'a', 't',
  'o', 'r', '\x00', 's', 'u', 'p', 'p', '-',
  'p', 'r', 'i', 'v', 'i', 'n', 'f', 'o',
  '\x00', 'b', 'l', 'o', 'c', 'k', '_', 'p',
  'a', 'd', 'd', 'i', 'n', 'g', '\x00', 'd',
  'i', 'g', 'e', 's', 't', '-', 'n', 'o',
  'i', 'n', 'i', 't', '\x00', 't', 'l', 's',
  '-', 'd', 'a', 't', 'a', '-', 's', 'i',
  'z', 'e', '\x00', 'k', 'e', 'm', 'r', 'i',
  '-', 'k', 'd', 'f', '-', 'a', 'l', 'g',
  '\x00', 'r', 's', 'a', '-', 'e', 'x', 'p',
  'o', 'n', 'e', 'n', 't', '1', '\x00', 'r',
  's', 'a', '-', 'e', 'x', 'p', 'o', 'n',
  'e', 'n', 't', '2', '\x00', 'r', 's', 'a',
  '-', 'e', 'x', 'p', 'o', 'n', 'e', 'n',
  't', '3', '\x00', 'r', 's', 'a', '-', 'e',
  'x', 'p', 'o', 'n', 'e', 'n', 't', '4',
  '\x00', 'r', 's', 'a', '-', 'e', 'x', 'p',
  'o', 'n', 'e', 'n', 't', '5', '\x00', 'r',
  's', 'a', '-', 'e', 'x', 'p', 'o', 'n',
  'e', 'n', 't', '6', '\x00', 'r', 's', 'a',
  '-', 'e', 'x', 'p', 'o', 'n', 'e', 'n',
  't', '7', '\x00', 'r', 's', 'a', '-', 'e',
  'x', 'p', 'o', 'n', 'e', 'n', 't', '8',
  '\x00', 'r', 's', 'a', '-', 'e', 'x', 'p',
  'o', 'n', 'e', 'n', 't', '9', '\x00', 's',
  'e', 'c', 'u', 'r', 'i', 't', 'y', '-',
  'b', 'i', 't', 's', '\x00', 'p', 'r', 'o',
  'v', 'i', 'd', 'e', 'r', '-', 'n', 'a',
  'm', 'e', '\x00', 'd', 'e', 't', 'e', 'r',
  'm', 'i', 'n', 'i', 's', 't', 'i', 'c',
  '\x00', 'a', 'l', 'g', 'o', 'r', 'i', 't',
  'h', 'm', '-', 'i', 'd', '\x00', 't', 'l',
  's', '-', 'g', 'r', 'o', 'u', 'p', '-',
  'i', 'd', '\x00', 't', 'l', 's', '-', 'm',
  'a', 'x', '-', 'd', 't', 'l', 's', '\x00',
  't', 'l', 's', '-', 'm', 'i', 'n', '-',
  'd', 't', 'l', 's', '\x00', 'i', 'v', '-',
  'g', 'e', 'n', 'e', 'r', 'a', 't', 'e',
  'd', '\x00', 'a', 'l', 'g', '_', 'i', 'd',
  '_', 'p', 'a', 'r', 'a', 'm', '\x00', 'd',
  'e', 'c', 'r', 'y', 'p', 't', '-', 'o',
  'n', 'l', 'y', '\x00', 'p', 'i', 'p', 'e',
  'l', 'i', 'n', 'e', '-', 't', 'a', 'g',
  '\x00', 't', 'l', 's', '-', 'm', 'a', 'c',
  '-', 's', 'i', 'z', 'e', '\x00', 'x', 't',
  's', '_', 's', 't', 'a', 'n', 'd', 'a',
  'r', 'd', '\x00', 'a', 'l', 'g', 'i', 'd',
  '-', 'a', 'b', 's', 'e', 'n', 't', '\x00',
  'm', 'a', 'x', '_', 'n', 'o', 'n', 'c',
  'e', 'l', 'e', 'n', '\x00', 'm', 'i', 'n',
  '_', 'n', 'o', 'n', 'c', 'e', 'l', 'e',
  'n', '\x00', 'm', 'a', 'x', 'm', 'e', 'm',
  '_', 'b', 'y', 't', 'e', 's', '\x00', 's',
  'u', 'p', 'p', '-', 'p', 'u', 'b', 'i',
  'n', 'f', 'o', '\x00', 'm', 'a', 'x', '_',
  'f', 'r', 'a', 'g', '_', 'l', 'e', 'n',
  '\x00', 'n', 'o', '-', 's', 'h', 'o', 'r',
  't', '-', 'm', 'a', 'c', '\x00', 'f', 'i',
  'e', 'l', 'd', '-', 'd', 'e', 'g', 'r',
  'e', 'e', '\x00', 'p', 'o', 'i', 'n', 't',
  '-', 'f', 'o', 'r', 'm', 'a', 't', '\x00',
  'r', 's', 'a', '-', 'e', 'x', 'p', 'o',
  'n', 'e', 'n', 't', '\x00', 'r', 's', 'a',
  '-', 'f', 'a', 'c', 't', 'o', 'r', '1',
  '0', '\x00', 't', 'e', 's', 't', '_', 'e',
  'n', 't', 'r', 'o', 'p', 'y', '\x00', 't',
  'e', 's', 't', '-', 'e', 'n', 't', 'r',
  'o', 'p', 'y', '\x00', 'm', 'g', 'f', '1',
  '-', 'd', 'i', 'g', 'e', 's', 't', '\x00',
  't', 'l', 's', '-', 'm', 'a', 'x', '-',
  't', 'l', 's', '\x00', 't', 'l', 's', '-',
  'm', 'i', 'n', '-', 't', 'l', 's', '\x00',
  'h', 'a', 's', '-', 'r', 'a', 'n', 'd',
  'k', 'e', 'y', '\x00', 't', 'l', 's', '-',
  'v', 'e', 'r', 's', 'i', 'o', 'n', '\x00',
  'm', 'a', 'x', '_', 'a', 'd', 'i', 'n',
  'l', 'e', 'n', '\x00', 'm', 'a', 'x', '_',
  'p', 'e', 'r', 's', 'l', 'e', 'n', '\x00',
  'r', 'a', 'n', 'd', 'o', 'm', '_', 'd',
  'a', 't', 'a', '\x00', 'r', 'e', 's', 'e',
  'e', 'd', '_', 't', 'i', 'm', 'e', '\x00',
  'e', 'a', 'r', 'l', 'y', '_', 'c', 'l',
  'e', 'a', 'n', '\x00', 'm', 'a', 'c', '_',
  'k', 'e', 'y', '_', 'l', 'e', 'n', '\x00',
  'p', 'a', 'r', 't', 'y', 'u', '-', 'i',
  'n', 'f', 'o', '\x00', 'p', 'a', 'r', 't',
  'y', 'v', '-', 'i', 'n', 'f', 'o', '\x00',
  'u', 's', 'e', '-', 'k', 'e', 'y', 'b',
  'i', 't', 's', '\x00', 'd', 'i', 'g', 'e',
  's', 't', '-', 's', 'i', 'z', 'e', '\x00',
  'g', 'r', 'o', 'u', 'p', '-', 'c', 'h',
  'e', 'c', 'k', '\x00', 'v', 'a', 'l', 'i',
  'd', 'a', 't', 'e', '-', 'p', 'q', '\x00',
  'r', 's', 'a', '-', 'f', 'a', 'c', 't',
  'o', 'r', '1', '\x00', 'r', 's', 'a', '-',
  'f', 'a', 'c', 't', 'o', 'r', '2', '\x00',
  'r', 's', 'a', '-', 'f', 'a', 'c', 't',
  'o', 'r', '3', '\x00', 'r', 's', 'a', '-',
  'f', 'a', 'c', 't', 'o', 'r', '4', '\x00',
  'r', 's', 'a', '-', 'f', 'a', 'c', 't',
  'o', 'r', '5', '\x00', 'r', 's', 'a', '-',
  'f', 'a', 'c', 't', 'o', 'r', '6', '\x00',
  'r', 's', 'a', '-', 'f', 'a', 'c', 't',
  'o', 'r', '7', '\x00', 'r', 's', 'a', '-',
  'f', 'a', 'c', 't', 'o', 'r', '8', '\x00',
  'r', 's', 'a', '-', 'f', 'a', 'c', 't',
  'o', 'r', '9', '\x00', 'm', 'a', 'x', '_',
  'r', 'e', 'q', 'u', 'e', 's', 't', '\x00',
  'f', 'i', 'n', 'g', 'e', 'r', 'p', 'r',
  'i', 'n', 't', '\x00', 'o', 'a', 'e', 'p',
  '-', 'l', 'a', 'b', 'e', 'l', '\x00', 't',
  'l', 's', 'i', 'v', 'f', 'i', 'x', 'e',
  'd', '\x00', 'u', 'p', 'd', 'a', 't', 'e',
  'd', '-', 'i', 'v', '\x00', 'k', 'd', 'f',
  '-', 'd', 'i', 'g', 'e', 's', 't', '\x00',
  'k', 'd', 'f', '-', 'o', 'u', 't', 'l',
  'e', 'n', '\x00', 's', 'e', 's', 's', 'i',
  'o', 'n', '_', 'i', 'd', '\x00', 'c', 'l',
  'i', 'e', 'n', 't', '_', 'k', 'e', 'y',
  '\x00', 's', 'e', 'r', 'v', 'e', 'r', '_',
  'k', 'e', 'y', '\x00', 'h', 's', '_', 'p',
  'a', 'd', 'd', 'i', 'n', 'g', '\x00', 'r',
  'e', 'a', 'd', '_', 'a', 'h', 'e', 'a',
  'd', '\x00', 's', 't', 'r', 'e', 'a', 'm',
  '_', 'm', 'a', 'c', '\x00', 'b', 'l', 'o',
  'c', 'k', '-', 's', 'i', 'z', 'e', '\x00',
  'i', 'n', 'p', 'u', 't', '-', 't', 'y',
  'p', 'e', '\x00', 'b', 'a', 's', 'i', 's',
  '-', 't', 'y', 'p', 'e', '\x00', 'f', 'i',
  'e', 'l', 'd', '-', 't', 'y', 'p', 'e',
  '\x00', 'v', 'a', 'l', 'i', 'd', 'a', 't',
  'e', '-', 'g', '\x00', 's', 'i', 'g', 'n',
  '-', 'c', 'h', 'e', 'c', 'k', '\x00', 'r',
  's', 'a', '-', 'f', 'a', 'c', 't', 'o',
  'r', '\x00', 't', 'e', 's', 't', '_', 'n',
  'o', 'n', 'c', 'e', '\x00', 'n', 'o', 'n',
  'c', 'e', '-', 't', 'y', 'p', 'e', '\x00',
  's', 'k', 'e', 'y', '-', 'a', 'l', 'i',
  'a', 's', '\x00', 'k', 'e', 'y', '-', 'l',
  'e', 'n', 'g', 't', 'h', '\x00', 't', 'l',
  's', 'a', 'a', 'd', 'p', 'a', 'd', '\x00',
  'b', 'l', 'o', 'c', 'k', 's', 'i', 'z',
  'e', '\x00', 'c', 'u', 's', 't', 'o', 'm',
  '-', 'i', 'v', '\x00', 't', 'l', 's', '-',
  'm', 'u', 'l', 't', 'i', '\x00', 'i', 't',
  'e', 'r', 'a', 't', 'i', 'o', 'n', '\x00',
  'p', 'o', 't', 'e', 'n', 't', 'i', 'a',
  'l', '\x00', 'e', 'm', 's', '_', 'c', 'h',
  'e', 'c', 'k', '\x00', 'a', 'c', 'v', 'p',
  '-', 'i', 'n', 'f', 'o', '\x00', 'c', 'l',
  'i', 'e', 'n', 't', '_', 'i', 'v', '\x00',
  's', 'e', 'r', 'v', 'e', 'r', '_', 'i',
  'v', '\x00', 'o', 'p', 'e', 'r', 'a', 't',
  'i', 'o', 'n', '\x00', 'd', 'a', 't', 'a',
  '-', 't', 'y', 'p', 'e', '\x00', 'r', 'e',
  'f', 'e', 'r', 'e', 'n', 'c', 'e', '\x00',
  'd', 'h', 'k', 'e', 'm', '-', 'i', 'k',
  'm', '\x00', 'b', 'u', 'i', 'l', 'd', 'i',
  'n', 'f', 'o', '\x00', 's', 'i', 'g', 'n',
  'a', 't', 'u', 'r', 'e', '\x00', 'r', 'a',
  'w', '-', 'b', 'y', 't', 'e', 's', '\x00',
  'p', 'a', 'd', '-', 'm', 'o', 'd', 'e',
  '\x00', 't', 'l', 's', 'i', 'v', 'g', 'e',
  'n', '\x00', 't', 'l', 's', 'i', 'v', 'i',
  'n', 'v', '\x00', 'c', 't', 's', '_', 'm',
  'o', 'd', 'e', '\x00', 'u', 's', 'e', '-',
  'b', 'i', 't', 's', '\x00', 'p', 'a', 'd',
  '-', 't', 'y', 'p', 'e', '\x00', 'k', 'd',
  'f', '-', 't', 'y', 'p', 'e', '\x00', 'c',
  'o', 'n', 's', 't', 'a', 'n', 't', '\x00',
  'c', '-', 'r', 'o', 'u', 'n', 'd', 's',
  '\x00', 'd', '-', 'r', 'o', 'u', 'n', 'd',
  's', '\x00', 'p', 'r', 'i', 'v', '_', 'l',
  'e', 'n', '\x00', 'c', 'o', 'f', 'a', 'c',
  't', 'o', 'r', '\x00', 'p', 'c', 'o', 'u',
  'n', 't', 'e', 'r', '\x00', 'm', 'a', 'x',
  '-', 's', 'i', 'z', 'e', '\x00', 's', 't',
  '-', 'p', 'h', 'a', 's', 'e', '\x00', 'g',
  'e', 'n', 'e', 'r', 'a', 't', 'e', '\x00',
  's', 't', 'r', 'e', 'n', 'g', 't', 'h',
  '\x00', 'i', 'n', 's', 't', 'a', 'n', 'c',
  'e', '\x00', 't', 'l', 's', '-', 'm', 'a',
  'c', '\x00', 's', 's', 'l', '3', '-', 'm',
  's', '\x00', 'k', 'd', 'f', '-', 'u', 'k',
  'm', '\x00', 'm', 'e', 'm', 'c', 'o', 's',
  't', '\x00', 'x', 'c', 'g', 'h', 'a', 's',
  'h', '\x00', 't', 'h', 'r', 'e', 'a', 'd',
  's', '\x00', 'o', 'p', 't', 'i', 'o', 'n',
  's', '\x00', 't', 'l', 's', 't', 'r', 'e',
  'e', '\x00', 'u', 's', 'e', '_', 'e', 't',
  'm', '\x00', 'r', 'i', '-', 't', 'y', 'p',
  'e', '\x00', 's', 'a', 'l', 't', 'l', 'e',
  'n', '\x00', 's', 't', '-', 'd', 'e', 's',
  'c', '\x00', 's', 't', '-', 't', 'y', 'p',
  'e', '\x00', 's', 'u', 'b', 'j', 'e', 'c',
  't', '\x00', 'c', 'i', 'p', 'h', 'e', 'r',
  '\x00', 'm', 'a', 'c', 'k', 'e', 'y', '\x00',
  't', 'a', 'g', 'l', 'e', 'n', '\x00', 't',
  'l', 's', 'a', 'a', 'd', '\x00', 'k', 'e',
  'y', 'l', 'e', 'n', '\x00', 'm', 'i', 'c',
  'a', 'l', 'g', '\x00', 'x', 'o', 'f', 'l',
  'e', 'n', '\x00', 'c', 'e', 'k', 'a', 'l',
  'g', '\x00', 'm', 'a', 'c', 'l', 'e', 'n',
  '\x00', 'p', 'r', 'e', 'f', 'i', 'x', '\x00',
  's', 'e', 'c', 'r', 'e', 't', '\x00', 'c',
  'u', 's', 't', 'o', 'm', '\x00', 'd', 'i',
  's', 't', 'i', 'd', '\x00', 'g', 'i', 'n',
  'd', 'e', 'x', '\x00', 'h', 'i', 'n', 'd',
  'e', 'x', '\x00', 'p', 'r', 'i', 'm', 'e',
  's', '\x00', 's', 't', 'a', 't', 'u', 's',
  '\x00', 'e', 'x', 'p', 'e', 'c', 't', '\x00',
  's', 'e', 'r', 'i', 'a', 'l', '\x00', 'i',
  'v', 'l', 'e', 'n', '\x00', 's', 'p', 'e',
  'e', 'd', '\x00', 'l', 'a', 'n', 'e', 's',
  '\x00', 'u', 's', 'e', '-', 'l', '\x00', 'p',
  'k', 'c', 's', '5', '\x00', 'o', 'r', 'd',
  'e', 'r', '\x00', 'p', 'b', 'i', 't', 's',
  '\x00', 'q', 'b', 'i', 't', 's', '\x00', 'g',
  'r', 'o', 'u', 'p', '\x00', 'r', 's', 'a',
  '-', 'a', '\x00', 'r', 's', 'a', '-', 'b',
  '\x00', 's', 't', 'a', 't', 'e', '\x00', 'a',
  'e', 'a', 'd', '\x00', 's', 'p', 'i', 'i',
  '\x00', 's', 'p', 'i', 'r', '\x00', 'i', 't',
  'e', 'r', '\x00', 'p', 'a', 's', 's', '\x00',
  's', 'a', 'l', 't', '\x00', 'i', 'k', 'm',
  'e', '\x00', 'p', 'r', 'i', 'v', '\x00', 'c',
  't', 's', '\x00', 'n', 'u', 'm', '\x00', 'p',
  'u', 'b', '\x00', 'x', 'o', 'f', '\x00', 'e',
  'i', 'd', '\x00', 'k', 'd', 'r', '\x00', 'm',
  'g', 'f', '\x00', 'x', 'p', '1', '\x00', 'x',
  'p', '2', '\x00', 'x', 'q', '1', '\x00', 'x',
  'q', '2', '\x00', 'k', 'a', 't', '\x00', 'n',
  'i', '\x00', 'n', 'r', '\x00', 'k', '1', '\x00',
  'k', '2', '\x00', 'k', '3', '\x00', 't', 'p',
  '\x00', 'q', 'x', '\x00', 'q', 'y', '\x00', 'x',
  'p', '\x00', 'x', 'q', '\x00', 'm', 'u', '\x00',
  'j', '\x00'
};

c_global const char *const OSSL_ALG_PARAM_algorithm_id = ossl_parameter_names_storage + 2481;

c_global const char *const OSSL_ALG_PARAM_algorithm_id_params = ossl_parameter_names_storage + 626;

c_global const char *const OSSL_ALG_PARAM_cipher = ossl_parameter_names_storage + 3802;

c_global const char *const OSSL_ALG_PARAM_digest = ossl_parameter_names_storage + 1366;

c_global const char *const OSSL_ALG_PARAM_fips_approved_indicator = ossl_parameter_names_storage + 1818;

c_global const char *const OSSL_ALG_PARAM_mac = ossl_parameter_names_storage + 1284;

c_global const char *const OSSL_ALG_PARAM_properties = ossl_parameter_names_storage + 1599;

c_global const char *const OSSL_ALG_PARAM_security_category = ossl_parameter_names_storage + 1110;

c_global const char *const OSSL_ASYM_CIPHER_PARAM_digest = ossl_parameter_names_storage + 1366;

c_global const char *const OSSL_ASYM_CIPHER_PARAM_fips_approved_indicator = ossl_parameter_names_storage + 1818;

c_global const char *const OSSL_ASYM_CIPHER_PARAM_fips_key_check = ossl_parameter_names_storage + 776;

c_global const char *const OSSL_ASYM_CIPHER_PARAM_fips_rsa_pkcs15_pad_disabled = ossl_parameter_names_storage + 52;

c_global const char *const OSSL_ASYM_CIPHER_PARAM_implicit_rejection = ossl_parameter_names_storage + 806;

c_global const char *const OSSL_ASYM_CIPHER_PARAM_mgf1_digest = ossl_parameter_names_storage + 2780;

c_global const char *const OSSL_ASYM_CIPHER_PARAM_mgf1_digest_props = ossl_parameter_names_storage + 1594;

c_global const char *const OSSL_ASYM_CIPHER_PARAM_oaep_digest = ossl_parameter_names_storage + 1366;

c_global const char *const OSSL_ASYM_CIPHER_PARAM_oaep_digest_props = ossl_parameter_names_storage + 1343;

c_global const char *const OSSL_ASYM_CIPHER_PARAM_oaep_label = ossl_parameter_names_storage + 3116;

c_global const char *const OSSL_ASYM_CIPHER_PARAM_pad_mode = ossl_parameter_names_storage + 3528;

c_global const char *const OSSL_ASYM_CIPHER_PARAM_properties = ossl_parameter_names_storage + 1599;

c_global const char *const OSSL_ASYM_CIPHER_PARAM_tls_client_version = ossl_parameter_names_storage + 825;

c_global const char *const OSSL_ASYM_CIPHER_PARAM_tls_negotiated_version = ossl_parameter_names_storage + 124;

c_global const char *const OSSL_CAPABILITY_TLS_GROUP_alg = ossl_parameter_names_storage + 2103;

c_global const char *const OSSL_CAPABILITY_TLS_GROUP_id = ossl_parameter_names_storage + 2494;

c_global const char *const OSSL_CAPABILITY_TLS_GROUP_is_kem = ossl_parameter_names_storage + 1254;

c_global const char *const OSSL_CAPABILITY_TLS_GROUP_max_dtls = ossl_parameter_names_storage + 2507;

c_global const char *const OSSL_CAPABILITY_TLS_GROUP_max_tls = ossl_parameter_names_storage + 2792;

c_global const char *const OSSL_CAPABILITY_TLS_GROUP_min_dtls = ossl_parameter_names_storage + 2520;

c_global const char *const OSSL_CAPABILITY_TLS_GROUP_min_tls = ossl_parameter_names_storage + 2804;

c_global const char *const OSSL_CAPABILITY_TLS_GROUP_name = ossl_parameter_names_storage + 1833;

c_global const char *const OSSL_CAPABILITY_TLS_GROUP_name_internal = ossl_parameter_names_storage + 76;

c_global const char *const OSSL_CAPABILITY_TLS_GROUP_security_bits = ossl_parameter_names_storage + 844;

c_global const char *const OSSL_CAPABILITY_TLS_SIGALG_code_point = ossl_parameter_names_storage + 239;

c_global const char *const OSSL_CAPABILITY_TLS_SIGALG_hash_name = ossl_parameter_names_storage + 437;

c_global const char *const OSSL_CAPABILITY_TLS_SIGALG_hash_oid = ossl_parameter_names_storage + 646;

c_global const char *const OSSL_CAPABILITY_TLS_SIGALG_iana_name = ossl_parameter_names_storage + 458;

c_global const char *const OSSL_CAPABILITY_TLS_SIGALG_keytype = ossl_parameter_names_storage + 863;

c_global const char *const OSSL_CAPABILITY_TLS_SIGALG_keytype_oid = ossl_parameter_names_storage + 147;

c_global const char *const OSSL_CAPABILITY_TLS_SIGALG_max_dtls = ossl_parameter_names_storage + 2507;

c_global const char *const OSSL_CAPABILITY_TLS_SIGALG_max_tls = ossl_parameter_names_storage + 2792;

c_global const char *const OSSL_CAPABILITY_TLS_SIGALG_min_dtls = ossl_parameter_names_storage + 2520;

c_global const char *const OSSL_CAPABILITY_TLS_SIGALG_min_tls = ossl_parameter_names_storage + 2804;

c_global const char *const OSSL_CAPABILITY_TLS_SIGALG_name = ossl_parameter_names_storage + 1610;

c_global const char *const OSSL_CAPABILITY_TLS_SIGALG_oid = ossl_parameter_names_storage + 1848;

c_global const char *const OSSL_CAPABILITY_TLS_SIGALG_security_bits = ossl_parameter_names_storage + 666;

c_global const char *const OSSL_CAPABILITY_TLS_SIGALG_sig_name = ossl_parameter_names_storage + 686;

c_global const char *const OSSL_CAPABILITY_TLS_SIGALG_sig_oid = ossl_parameter_names_storage + 882;

c_global const char *const OSSL_CIPHER_HMAC_PARAM_mac = ossl_parameter_names_storage + 2581;

c_global const char *const OSSL_CIPHER_PARAM_aead = ossl_parameter_names_storage + 4007;

c_global const char *const OSSL_CIPHER_PARAM_aead_ivlen = ossl_parameter_names_storage + 3935;

c_global const char *const OSSL_CIPHER_PARAM_aead_iv_generated = ossl_parameter_names_storage + 2533;

c_global const char *const OSSL_CIPHER_PARAM_aead_mac_key = ossl_parameter_names_storage + 3809;

c_global const char *const OSSL_CIPHER_PARAM_aead_tag = ossl_parameter_names_storage + 2581;

c_global const char *const OSSL_CIPHER_PARAM_aead_taglen = ossl_parameter_names_storage + 3816;

c_global const char *const OSSL_CIPHER_PARAM_aead_tls1_aad = ossl_parameter_names_storage + 3823;

c_global const char *const OSSL_CIPHER_PARAM_aead_tls1_aad_pad = ossl_parameter_names_storage + 3358;

c_global const char *const OSSL_CIPHER_PARAM_aead_tls1_get_iv_gen = ossl_parameter_names_storage + 3537;

c_global const char *const OSSL_CIPHER_PARAM_aead_tls1_iv_fixed = ossl_parameter_names_storage + 3127;

c_global const char *const OSSL_CIPHER_PARAM_aead_tls1_set_iv_inv = ossl_parameter_names_storage + 3546;

c_global const char *const OSSL_CIPHER_PARAM_algorithm_id = ossl_parameter_names_storage + 2481;

c_global const char *const OSSL_CIPHER_PARAM_algorithm_id_params = ossl_parameter_names_storage + 626;

c_global const char *const OSSL_CIPHER_PARAM_algorithm_id_params_old = ossl_parameter_names_storage + 2546;

c_global const char *const OSSL_CIPHER_PARAM_block_size = ossl_parameter_names_storage + 3368;

c_global const char *const OSSL_CIPHER_PARAM_cts = ossl_parameter_names_storage + 4047;

c_global const char *const OSSL_CIPHER_PARAM_cts_mode = ossl_parameter_names_storage + 3555;

c_global const char *const OSSL_CIPHER_PARAM_custom_iv = ossl_parameter_names_storage + 3378;

c_global const char *const OSSL_CIPHER_PARAM_decrypt_only = ossl_parameter_names_storage + 2559;

c_global const char *const OSSL_CIPHER_PARAM_encrypt_then_mac = ossl_parameter_names_storage + 1271;

c_global const char *const OSSL_CIPHER_PARAM_fips_approved_indicator = ossl_parameter_names_storage + 1818;

c_global const char *const OSSL_CIPHER_PARAM_fips_encrypt_check = ossl_parameter_names_storage + 2117;

c_global const char *const OSSL_CIPHER_PARAM_has_rand_key = ossl_parameter_names_storage + 2816;

c_global const char *const OSSL_CIPHER_PARAM_iv = ossl_parameter_names_storage + 3146;

c_global const char *const OSSL_CIPHER_PARAM_ivlen = ossl_parameter_names_storage + 3935;

c_global const char *const OSSL_CIPHER_PARAM_keylen = ossl_parameter_names_storage + 3830;

c_global const char *const OSSL_CIPHER_PARAM_mode = ossl_parameter_names_storage + 934;

c_global const char *const OSSL_CIPHER_PARAM_num = ossl_parameter_names_storage + 4051;

c_global const char *const OSSL_CIPHER_PARAM_padding = ossl_parameter_names_storage + 2263;

c_global const char *const OSSL_CIPHER_PARAM_pipeline_aead_tag = ossl_parameter_names_storage + 2572;

c_global const char *const OSSL_CIPHER_PARAM_random_key = ossl_parameter_names_storage + 2820;

c_global const char *const OSSL_CIPHER_PARAM_rc2_keybits = ossl_parameter_names_storage + 2940;

c_global const char *const OSSL_CIPHER_PARAM_rounds = ossl_parameter_names_storage + 3602;

c_global const char *const OSSL_CIPHER_PARAM_speed = ossl_parameter_names_storage + 3941;

c_global const char *const OSSL_CIPHER_PARAM_tls1_multiblock = ossl_parameter_names_storage + 3388;

c_global const char *const OSSL_CIPHER_PARAM_tls1_multiblock_aad = ossl_parameter_names_storage + 2131;

c_global const char *const OSSL_CIPHER_PARAM_tls1_multiblock_aad_packlen = ossl_parameter_names_storage + 479;

c_global const char *const OSSL_CIPHER_PARAM_tls1_multiblock_enc = ossl_parameter_names_storage + 2145;

c_global const char *const OSSL_CIPHER_PARAM_tls1_multiblock_enc_in = ossl_parameter_names_storage + 1626;

c_global const char *const OSSL_CIPHER_PARAM_tls1_multiblock_enc_len = ossl_parameter_names_storage + 1288;

c_global const char *const OSSL_CIPHER_PARAM_tls1_multiblock_interleave = ossl_parameter_names_storage + 500;

c_global const char *const OSSL_CIPHER_PARAM_tls1_multiblock_max_bufsize = ossl_parameter_names_storage + 901;

c_global const char *const OSSL_CIPHER_PARAM_tls1_multiblock_max_send_fragment = ossl_parameter_names_storage + 521;

c_global const char *const OSSL_CIPHER_PARAM_tls_mac = ossl_parameter_names_storage + 3690;

c_global const char *const OSSL_CIPHER_PARAM_tls_mac_size = ossl_parameter_names_storage + 2585;

c_global const char *const OSSL_CIPHER_PARAM_tls_version = ossl_parameter_names_storage + 2828;

c_global const char *const OSSL_CIPHER_PARAM_updated_iv = ossl_parameter_names_storage + 3138;

c_global const char *const OSSL_CIPHER_PARAM_use_bits = ossl_parameter_names_storage + 3564;

c_global const char *const OSSL_CIPHER_PARAM_xts_standard = ossl_parameter_names_storage + 2598;

c_global const char *const OSSL_DECODER_PARAM_properties = ossl_parameter_names_storage + 1599;

c_global const char *const OSSL_DIGEST_PARAM_algid_absent = ossl_parameter_names_storage + 2611;

c_global const char *const OSSL_DIGEST_PARAM_block_size = ossl_parameter_names_storage + 3368;

c_global const char *const OSSL_DIGEST_PARAM_customization = ossl_parameter_names_storage + 2159;

c_global const char *const OSSL_DIGEST_PARAM_domain_separator = ossl_parameter_names_storage + 1305;

c_global const char *const OSSL_DIGEST_PARAM_fips_approved_indicator = ossl_parameter_names_storage + 1818;

c_global const char *const OSSL_DIGEST_PARAM_function_name = ossl_parameter_names_storage + 2173;

c_global const char *const OSSL_DIGEST_PARAM_micalg = ossl_parameter_names_storage + 3837;

c_global const char *const OSSL_DIGEST_PARAM_mu_context_string = ossl_parameter_names_storage + 1863;

c_global const char *const OSSL_DIGEST_PARAM_mu_digest = ossl_parameter_names_storage + 1366;

c_global const char *const OSSL_DIGEST_PARAM_mu_properties = ossl_parameter_names_storage + 1599;

c_global const char *const OSSL_DIGEST_PARAM_mu_pub_key = ossl_parameter_names_storage + 4055;

c_global const char *const OSSL_DIGEST_PARAM_pad_type = ossl_parameter_names_storage + 3573;

c_global const char *const OSSL_DIGEST_PARAM_properties = ossl_parameter_names_storage + 1599;

c_global const char *const OSSL_DIGEST_PARAM_size = ossl_parameter_names_storage + 2294;

c_global const char *const OSSL_DIGEST_PARAM_ssl3_ms = ossl_parameter_names_storage + 3698;

c_global const char *const OSSL_DIGEST_PARAM_xof = ossl_parameter_names_storage + 4059;

c_global const char *const OSSL_DIGEST_PARAM_xoflen = ossl_parameter_names_storage + 3844;

c_global const char *const OSSL_DRBG_PARAM_cipher = ossl_parameter_names_storage + 3802;

c_global const char *const OSSL_DRBG_PARAM_digest = ossl_parameter_names_storage + 1366;

c_global const char *const OSSL_DRBG_PARAM_entropy_required = ossl_parameter_names_storage + 1322;

c_global const char *const OSSL_DRBG_PARAM_fips_approved_indicator = ossl_parameter_names_storage + 1818;

c_global const char *const OSSL_DRBG_PARAM_fips_digest_check = ossl_parameter_names_storage + 203;

c_global const char *const OSSL_DRBG_PARAM_mac = ossl_parameter_names_storage + 1284;

c_global const char *const OSSL_DRBG_PARAM_max_adinlen = ossl_parameter_names_storage + 2840;

c_global const char *const OSSL_DRBG_PARAM_max_entropylen = ossl_parameter_names_storage + 1878;

c_global const char *const OSSL_DRBG_PARAM_max_length = ossl_parameter_names_storage + 2187;

c_global const char *const OSSL_DRBG_PARAM_max_noncelen = ossl_parameter_names_storage + 2624;

c_global const char *const OSSL_DRBG_PARAM_max_perslen = ossl_parameter_names_storage + 2852;

c_global const char *const OSSL_DRBG_PARAM_min_entropylen = ossl_parameter_names_storage + 1893;

c_global const char *const OSSL_DRBG_PARAM_min_length = ossl_parameter_names_storage + 2201;

c_global const char *const OSSL_DRBG_PARAM_min_noncelen = ossl_parameter_names_storage + 2637;

c_global const char *const OSSL_DRBG_PARAM_prediction_resistance = ossl_parameter_names_storage + 261;

c_global const char *const OSSL_DRBG_PARAM_properties = ossl_parameter_names_storage + 1599;

c_global const char *const OSSL_DRBG_PARAM_random_data = ossl_parameter_names_storage + 2864;

c_global const char *const OSSL_DRBG_PARAM_reseed_counter = ossl_parameter_names_storage + 1908;

c_global const char *const OSSL_DRBG_PARAM_reseed_requests = ossl_parameter_names_storage + 1642;

c_global const char *const OSSL_DRBG_PARAM_reseed_time = ossl_parameter_names_storage + 2876;

c_global const char *const OSSL_DRBG_PARAM_reseed_time_interval = ossl_parameter_names_storage + 542;

c_global const char *const OSSL_DRBG_PARAM_size = ossl_parameter_names_storage + 2294;

c_global const char *const OSSL_DRBG_PARAM_use_df = ossl_parameter_names_storage + 100;

c_global const char *const OSSL_ENCODER_PARAM_cipher = ossl_parameter_names_storage + 3802;

c_global const char *const OSSL_ENCODER_PARAM_encrypt_level = ossl_parameter_names_storage + 2215;

c_global const char *const OSSL_ENCODER_PARAM_properties = ossl_parameter_names_storage + 1599;

c_global const char *const OSSL_ENCODER_PARAM_save_parameters = ossl_parameter_names_storage + 1658;

c_global const char *const OSSL_EXCHANGE_PARAM_ec_ecdh_cofactor_mode = ossl_parameter_names_storage + 920;

c_global const char *const OSSL_EXCHANGE_PARAM_fips_approved_indicator = ossl_parameter_names_storage + 1818;

c_global const char *const OSSL_EXCHANGE_PARAM_fips_digest_check = ossl_parameter_names_storage + 203;

c_global const char *const OSSL_EXCHANGE_PARAM_fips_ecdh_cofactor_check = ossl_parameter_names_storage + 706;

c_global const char *const OSSL_EXCHANGE_PARAM_fips_key_check = ossl_parameter_names_storage + 776;

c_global const char *const OSSL_EXCHANGE_PARAM_kdf_digest = ossl_parameter_names_storage + 3149;

c_global const char *const OSSL_EXCHANGE_PARAM_kdf_digest_props = ossl_parameter_names_storage + 1339;

c_global const char *const OSSL_EXCHANGE_PARAM_kdf_outlen = ossl_parameter_names_storage + 3160;

c_global const char *const OSSL_EXCHANGE_PARAM_kdf_type = ossl_parameter_names_storage + 3582;

c_global const char *const OSSL_EXCHANGE_PARAM_kdf_ukm = ossl_parameter_names_storage + 3706;

c_global const char *const OSSL_EXCHANGE_PARAM_pad = ossl_parameter_names_storage + 3364;

c_global const char *const OSSL_GEN_PARAM_iteration = ossl_parameter_names_storage + 3398;

c_global const char *const OSSL_GEN_PARAM_potential = ossl_parameter_names_storage + 3408;

c_global const char *const OSSL_KDF_PARAM_argon2_ad = ossl_parameter_names_storage + 2142;

c_global const char *const OSSL_KDF_PARAM_argon2_lanes = ossl_parameter_names_storage + 3947;

c_global const char *const OSSL_KDF_PARAM_argon2_memcost = ossl_parameter_names_storage + 3714;

c_global const char *const OSSL_KDF_PARAM_argon2_version = ossl_parameter_names_storage + 139;

c_global const char *const OSSL_KDF_PARAM_cek_alg = ossl_parameter_names_storage + 3851;

c_global const char *const OSSL_KDF_PARAM_cipher = ossl_parameter_names_storage + 3802;

c_global const char *const OSSL_KDF_PARAM_cipher_key_len = ossl_parameter_names_storage + 1923;

c_global const char *const OSSL_KDF_PARAM_constant = ossl_parameter_names_storage + 3591;

c_global const char *const OSSL_KDF_PARAM_data = ossl_parameter_names_storage + 1978;

c_global const char *const OSSL_KDF_PARAM_digest = ossl_parameter_names_storage + 1366;

c_global const char *const OSSL_KDF_PARAM_early_clean = ossl_parameter_names_storage + 2888;

c_global const char *const OSSL_KDF_PARAM_fips_approved_indicator = ossl_parameter_names_storage + 1818;

c_global const char *const OSSL_KDF_PARAM_fips_digest_check = ossl_parameter_names_storage + 203;

c_global const char *const OSSL_KDF_PARAM_fips_ems_check = ossl_parameter_names_storage + 3418;

c_global const char *const OSSL_KDF_PARAM_fips_key_check = ossl_parameter_names_storage + 776;

c_global const char *const OSSL_KDF_PARAM_hmacdrbg_entropy = ossl_parameter_names_storage + 2759;

c_global const char *const OSSL_KDF_PARAM_hmacdrbg_nonce = ossl_parameter_names_storage + 3319;

c_global const char *const OSSL_KDF_PARAM_ikev2kdf_ni = ossl_parameter_names_storage + 4095;

c_global const char *const OSSL_KDF_PARAM_ikev2kdf_nr = ossl_parameter_names_storage + 4098;

c_global const char *const OSSL_KDF_PARAM_ikev2kdf_spii = ossl_parameter_names_storage + 4012;

c_global const char *const OSSL_KDF_PARAM_ikev2kdf_spir = ossl_parameter_names_storage + 4017;

c_global const char *const OSSL_KDF_PARAM_info = ossl_parameter_names_storage + 2252;

c_global const char *const OSSL_KDF_PARAM_iter = ossl_parameter_names_storage + 4022;

c_global const char *const OSSL_KDF_PARAM_iv_len = ossl_parameter_names_storage + 3620;

c_global const char *const OSSL_KDF_PARAM_kbkdf_r = ossl_parameter_names_storage + 744;

c_global const char *const OSSL_KDF_PARAM_kbkdf_use_l = ossl_parameter_names_storage + 3953;

c_global const char *const OSSL_KDF_PARAM_kbkdf_use_separator = ossl_parameter_names_storage + 2229;

c_global const char *const OSSL_KDF_PARAM_key = ossl_parameter_names_storage + 1142;

c_global const char *const OSSL_KDF_PARAM_label = ossl_parameter_names_storage + 3121;

c_global const char *const OSSL_KDF_PARAM_mac = ossl_parameter_names_storage + 1284;

c_global const char *const OSSL_KDF_PARAM_mac_key_len = ossl_parameter_names_storage + 2900;

c_global const char *const OSSL_KDF_PARAM_mac_size = ossl_parameter_names_storage + 3858;

c_global const char *const OSSL_KDF_PARAM_mode = ossl_parameter_names_storage + 934;

c_global const char *const OSSL_KDF_PARAM_password = ossl_parameter_names_storage + 4027;

c_global const char *const OSSL_KDF_PARAM_pkcs12_id = ossl_parameter_names_storage + 167;

c_global const char *const OSSL_KDF_PARAM_pkcs5 = ossl_parameter_names_storage + 3959;

c_global const char *const OSSL_KDF_PARAM_prefix = ossl_parameter_names_storage + 3865;

c_global const char *const OSSL_KDF_PARAM_properties = ossl_parameter_names_storage + 1599;

c_global const char *const OSSL_KDF_PARAM_salt = ossl_parameter_names_storage + 4032;

c_global const char *const OSSL_KDF_PARAM_scrypt_maxmem = ossl_parameter_names_storage + 2650;

c_global const char *const OSSL_KDF_PARAM_scrypt_n = ossl_parameter_names_storage + 122;

c_global const char *const OSSL_KDF_PARAM_scrypt_p = ossl_parameter_names_storage + 3987;

c_global const char *const OSSL_KDF_PARAM_scrypt_r = ossl_parameter_names_storage + 744;

c_global const char *const OSSL_KDF_PARAM_secret = ossl_parameter_names_storage + 3872;

c_global const char *const OSSL_KDF_PARAM_seed = ossl_parameter_names_storage + 953;

c_global const char *const OSSL_KDF_PARAM_size = ossl_parameter_names_storage + 2294;

c_global const char *const OSSL_KDF_PARAM_snmpkdf_eid = ossl_parameter_names_storage + 4063;

c_global const char *const OSSL_KDF_PARAM_srtpkdf_index = ossl_parameter_names_storage + 3894;

c_global const char *const OSSL_KDF_PARAM_srtpkdf_kdr = ossl_parameter_names_storage + 4067;

c_global const char *const OSSL_KDF_PARAM_srtpkdf_label = ossl_parameter_names_storage + 3121;

c_global const char *const OSSL_KDF_PARAM_sshkdf_session_id = ossl_parameter_names_storage + 3171;

c_global const char *const OSSL_KDF_PARAM_sshkdf_type = ossl_parameter_names_storage + 188;

c_global const char *const OSSL_KDF_PARAM_sshkdf_xcghash = ossl_parameter_names_storage + 3722;

c_global const char *const OSSL_KDF_PARAM_threads = ossl_parameter_names_storage + 3730;

c_global const char *const OSSL_KDF_PARAM_ukm = ossl_parameter_names_storage + 3710;

c_global const char *const OSSL_KDF_PARAM_x942_acvpinfo = ossl_parameter_names_storage + 3428;

c_global const char *const OSSL_KDF_PARAM_x942_partyuinfo = ossl_parameter_names_storage + 2912;

c_global const char *const OSSL_KDF_PARAM_x942_partyvinfo = ossl_parameter_names_storage + 2924;

c_global const char *const OSSL_KDF_PARAM_x942_supp_privinfo = ossl_parameter_names_storage + 2243;

c_global const char *const OSSL_KDF_PARAM_x942_supp_pubinfo = ossl_parameter_names_storage + 2663;

c_global const char *const OSSL_KDF_PARAM_x942_use_keybits = ossl_parameter_names_storage + 2936;

c_global const char *const OSSL_KDF_PURPOSE_client_cipher_key = ossl_parameter_names_storage + 1128;

c_global const char *const OSSL_KDF_PURPOSE_client_iv = ossl_parameter_names_storage + 3438;

c_global const char *const OSSL_KDF_PURPOSE_client_key = ossl_parameter_names_storage + 3182;

c_global const char *const OSSL_KDF_PURPOSE_client_mac_key = ossl_parameter_names_storage + 1938;

c_global const char *const OSSL_KDF_PURPOSE_server_cipher_key = ossl_parameter_names_storage + 1146;

c_global const char *const OSSL_KDF_PURPOSE_server_iv = ossl_parameter_names_storage + 3448;

c_global const char *const OSSL_KDF_PURPOSE_server_key = ossl_parameter_names_storage + 3193;

c_global const char *const OSSL_KDF_PURPOSE_server_mac_key = ossl_parameter_names_storage + 1953;

c_global const char *const OSSL_KEM_PARAM_fips_approved_indicator = ossl_parameter_names_storage + 1818;

c_global const char *const OSSL_KEM_PARAM_fips_key_check = ossl_parameter_names_storage + 776;

c_global const char *const OSSL_KEM_PARAM_ikme = ossl_parameter_names_storage + 4037;

c_global const char *const OSSL_KEM_PARAM_operation = ossl_parameter_names_storage + 3458;

c_global const char *const OSSL_LIBSSL_RECORD_LAYER_PARAM_block_padding = ossl_parameter_names_storage + 2257;

c_global const char *const OSSL_LIBSSL_RECORD_LAYER_PARAM_hs_padding = ossl_parameter_names_storage + 3204;

c_global const char *const OSSL_LIBSSL_RECORD_LAYER_PARAM_max_early_data = ossl_parameter_names_storage + 1968;

c_global const char *const OSSL_LIBSSL_RECORD_LAYER_PARAM_max_frag_len = ossl_parameter_names_storage + 2676;

c_global const char *const OSSL_LIBSSL_RECORD_LAYER_PARAM_mode = ossl_parameter_names_storage + 934;

c_global const char *const OSSL_LIBSSL_RECORD_LAYER_PARAM_options = ossl_parameter_names_storage + 3738;

c_global const char *const OSSL_LIBSSL_RECORD_LAYER_PARAM_read_ahead = ossl_parameter_names_storage + 3215;

c_global const char *const OSSL_LIBSSL_RECORD_LAYER_PARAM_stream_mac = ossl_parameter_names_storage + 3226;

c_global const char *const OSSL_LIBSSL_RECORD_LAYER_PARAM_tlstree = ossl_parameter_names_storage + 3746;

c_global const char *const OSSL_LIBSSL_RECORD_LAYER_PARAM_use_etm = ossl_parameter_names_storage + 3754;

c_global const char *const OSSL_LIBSSL_RECORD_LAYER_read_buffer_len = ossl_parameter_names_storage + 1674;

c_global const char *const OSSL_MAC_PARAM_block_size = ossl_parameter_names_storage + 3237;

c_global const char *const OSSL_MAC_PARAM_cipher = ossl_parameter_names_storage + 3802;

c_global const char *const OSSL_MAC_PARAM_custom = ossl_parameter_names_storage + 3879;

c_global const char *const OSSL_MAC_PARAM_c_rounds = ossl_parameter_names_storage + 3600;

c_global const char *const OSSL_MAC_PARAM_digest = ossl_parameter_names_storage + 1366;

c_global const char *const OSSL_MAC_PARAM_digest_noinit = ossl_parameter_names_storage + 2271;

c_global const char *const OSSL_MAC_PARAM_digest_oneshot = ossl_parameter_names_storage + 1983;

c_global const char *const OSSL_MAC_PARAM_d_rounds = ossl_parameter_names_storage + 3609;

c_global const char *const OSSL_MAC_PARAM_fips_approved_indicator = ossl_parameter_names_storage + 1818;

c_global const char *const OSSL_MAC_PARAM_fips_key_check = ossl_parameter_names_storage + 776;

c_global const char *const OSSL_MAC_PARAM_fips_no_short_mac = ossl_parameter_names_storage + 2689;

c_global const char *const OSSL_MAC_PARAM_iv = ossl_parameter_names_storage + 3146;

c_global const char *const OSSL_MAC_PARAM_key = ossl_parameter_names_storage + 1142;

c_global const char *const OSSL_MAC_PARAM_properties = ossl_parameter_names_storage + 1599;

c_global const char *const OSSL_MAC_PARAM_salt = ossl_parameter_names_storage + 4032;

c_global const char *const OSSL_MAC_PARAM_size = ossl_parameter_names_storage + 2294;

c_global const char *const OSSL_MAC_PARAM_tls_data_size = ossl_parameter_names_storage + 2285;

c_global const char *const OSSL_MAC_PARAM_xof = ossl_parameter_names_storage + 4059;

c_global const char *const OSSL_OBJECT_PARAM_data = ossl_parameter_names_storage + 1978;

c_global const char *const OSSL_OBJECT_PARAM_data_structure = ossl_parameter_names_storage + 1998;

c_global const char *const OSSL_OBJECT_PARAM_data_type = ossl_parameter_names_storage + 3468;

c_global const char *const OSSL_OBJECT_PARAM_desc = ossl_parameter_names_storage + 3781;

c_global const char *const OSSL_OBJECT_PARAM_input_type = ossl_parameter_names_storage + 3248;

c_global const char *const OSSL_OBJECT_PARAM_reference = ossl_parameter_names_storage + 3478;

c_global const char *const OSSL_OBJECT_PARAM_type = ossl_parameter_names_storage + 188;

c_global const char *const OSSL_PASSPHRASE_PARAM_info = ossl_parameter_names_storage + 2252;

c_global const char *const OSSL_PKEY_PARAM_algorithm_id = ossl_parameter_names_storage + 2481;

c_global const char *const OSSL_PKEY_PARAM_algorithm_id_params = ossl_parameter_names_storage + 626;

c_global const char *const OSSL_PKEY_PARAM_bits = ossl_parameter_names_storage + 681;

c_global const char *const OSSL_PKEY_PARAM_cipher = ossl_parameter_names_storage + 3802;

c_global const char *const OSSL_PKEY_PARAM_cms_kemri_kdf_algorithm = ossl_parameter_names_storage + 2299;

c_global const char *const OSSL_PKEY_PARAM_cms_ri_type = ossl_parameter_names_storage + 3762;

c_global const char *const OSSL_PKEY_PARAM_default_digest = ossl_parameter_names_storage + 2013;

c_global const char *const OSSL_PKEY_PARAM_dhkem_ikm = ossl_parameter_names_storage + 3488;

c_global const char *const OSSL_PKEY_PARAM_dh_generator = ossl_parameter_names_storage + 726;

c_global const char *const OSSL_PKEY_PARAM_dh_priv_len = ossl_parameter_names_storage + 3618;

c_global const char *const OSSL_PKEY_PARAM_digest = ossl_parameter_names_storage + 1366;

c_global const char *const OSSL_PKEY_PARAM_digest_size = ossl_parameter_names_storage + 2948;

c_global const char *const OSSL_PKEY_PARAM_dist_id = ossl_parameter_names_storage + 3886;

c_global const char *const OSSL_PKEY_PARAM_ec_a = ossl_parameter_names_storage + 1981;

c_global const char *const OSSL_PKEY_PARAM_ec_b = ossl_parameter_names_storage + 3999;

c_global const char *const OSSL_PKEY_PARAM_ec_char2_m = ossl_parameter_names_storage + 1252;

c_global const char *const OSSL_PKEY_PARAM_ec_char2_pp_k1 = ossl_parameter_names_storage + 4101;

c_global const char *const OSSL_PKEY_PARAM_ec_char2_pp_k2 = ossl_parameter_names_storage + 4104;

c_global const char *const OSSL_PKEY_PARAM_ec_char2_pp_k3 = ossl_parameter_names_storage + 4107;

c_global const char *const OSSL_PKEY_PARAM_ec_char2_tp_basis = ossl_parameter_names_storage + 4110;

c_global const char *const OSSL_PKEY_PARAM_ec_char2_type = ossl_parameter_names_storage + 3259;

c_global const char *const OSSL_PKEY_PARAM_ec_cofactor = ossl_parameter_names_storage + 3627;

c_global const char *const OSSL_PKEY_PARAM_ec_decoded_from_explicit_params = ossl_parameter_names_storage + 283;

c_global const char *const OSSL_PKEY_PARAM_ec_encoding = ossl_parameter_names_storage + 1568;

c_global const char *const OSSL_PKEY_PARAM_ec_field_degree = ossl_parameter_names_storage + 2702;

c_global const char *const OSSL_PKEY_PARAM_ec_field_type = ossl_parameter_names_storage + 3270;

c_global const char *const OSSL_PKEY_PARAM_ec_generator = ossl_parameter_names_storage + 736;

c_global const char *const OSSL_PKEY_PARAM_ec_group_check_type = ossl_parameter_names_storage + 2960;

c_global const char *const OSSL_PKEY_PARAM_ec_include_public = ossl_parameter_names_storage + 2028;

c_global const char *const OSSL_PKEY_PARAM_ec_order = ossl_parameter_names_storage + 3965;

c_global const char *const OSSL_PKEY_PARAM_ec_p = ossl_parameter_names_storage + 3987;

c_global const char *const OSSL_PKEY_PARAM_ec_point_conversion_format = ossl_parameter_names_storage + 2715;

c_global const char *const OSSL_PKEY_PARAM_ec_pub_x = ossl_parameter_names_storage + 4113;

c_global const char *const OSSL_PKEY_PARAM_ec_pub_y = ossl_parameter_names_storage + 4116;

c_global const char *const OSSL_PKEY_PARAM_ec_seed = ossl_parameter_names_storage + 953;

c_global const char *const OSSL_PKEY_PARAM_encoded_public_key = ossl_parameter_names_storage + 1690;

c_global const char *const OSSL_PKEY_PARAM_ffc_cofactor = ossl_parameter_names_storage + 4128;

c_global const char *const OSSL_PKEY_PARAM_ffc_digest = ossl_parameter_names_storage + 1366;

c_global const char *const OSSL_PKEY_PARAM_ffc_digest_props = ossl_parameter_names_storage + 1599;

c_global const char *const OSSL_PKEY_PARAM_ffc_g = ossl_parameter_names_storage + 540;

c_global const char *const OSSL_PKEY_PARAM_ffc_gindex = ossl_parameter_names_storage + 3893;

c_global const char *const OSSL_PKEY_PARAM_ffc_h = ossl_parameter_names_storage + 3900;

c_global const char *const OSSL_PKEY_PARAM_ffc_p = ossl_parameter_names_storage + 3987;

c_global const char *const OSSL_PKEY_PARAM_ffc_pbits = ossl_parameter_names_storage + 3971;

c_global const char *const OSSL_PKEY_PARAM_ffc_pcounter = ossl_parameter_names_storage + 3636;

c_global const char *const OSSL_PKEY_PARAM_ffc_q = ossl_parameter_names_storage + 1032;

c_global const char *const OSSL_PKEY_PARAM_ffc_qbits = ossl_parameter_names_storage + 3977;

c_global const char *const OSSL_PKEY_PARAM_ffc_seed = ossl_parameter_names_storage + 953;

c_global const char *const OSSL_PKEY_PARAM_ffc_type = ossl_parameter_names_storage + 188;

c_global const char *const OSSL_PKEY_PARAM_ffc_validate_g = ossl_parameter_names_storage + 3281;

c_global const char *const OSSL_PKEY_PARAM_ffc_validate_legacy = ossl_parameter_names_storage + 1706;

c_global const char *const OSSL_PKEY_PARAM_ffc_validate_pq = ossl_parameter_names_storage + 2972;

c_global const char *const OSSL_PKEY_PARAM_fips_approved_indicator = ossl_parameter_names_storage + 1818;

c_global const char *const OSSL_PKEY_PARAM_fips_digest_check = ossl_parameter_names_storage + 203;

c_global const char *const OSSL_PKEY_PARAM_fips_key_check = ossl_parameter_names_storage + 776;

c_global const char *const OSSL_PKEY_PARAM_fips_sign_check = ossl_parameter_names_storage + 3292;

c_global const char *const OSSL_PKEY_PARAM_group_name = ossl_parameter_names_storage + 3983;

c_global const char *const OSSL_PKEY_PARAM_implicit_rejection = ossl_parameter_names_storage + 806;

c_global const char *const OSSL_PKEY_PARAM_mandatory_digest = ossl_parameter_names_storage + 1356;

c_global const char *const OSSL_PKEY_PARAM_maskgenfunc = ossl_parameter_names_storage + 4071;

c_global const char *const OSSL_PKEY_PARAM_max_size = ossl_parameter_names_storage + 3645;

c_global const char *const OSSL_PKEY_PARAM_mgf1_digest = ossl_parameter_names_storage + 2780;

c_global const char *const OSSL_PKEY_PARAM_mgf1_properties = ossl_parameter_names_storage + 1594;

c_global const char *const OSSL_PKEY_PARAM_ml_dsa_input_formats = ossl_parameter_names_storage + 563;

c_global const char *const OSSL_PKEY_PARAM_ml_dsa_output_formats = ossl_parameter_names_storage + 305;

c_global const char *const OSSL_PKEY_PARAM_ml_dsa_prefer_seed = ossl_parameter_names_storage + 939;

c_global const char *const OSSL_PKEY_PARAM_ml_dsa_retain_seed = ossl_parameter_names_storage + 958;

c_global const char *const OSSL_PKEY_PARAM_ml_dsa_seed = ossl_parameter_names_storage + 953;

c_global const char *const OSSL_PKEY_PARAM_ml_kem_import_pct_type = ossl_parameter_names_storage + 170;

c_global const char *const OSSL_PKEY_PARAM_ml_kem_input_formats = ossl_parameter_names_storage + 584;

c_global const char *const OSSL_PKEY_PARAM_ml_kem_output_formats = ossl_parameter_names_storage + 327;

c_global const char *const OSSL_PKEY_PARAM_ml_kem_prefer_seed = ossl_parameter_names_storage + 977;

c_global const char *const OSSL_PKEY_PARAM_ml_kem_retain_seed = ossl_parameter_names_storage + 996;

c_global const char *const OSSL_PKEY_PARAM_ml_kem_seed = ossl_parameter_names_storage + 953;

c_global const char *const OSSL_PKEY_PARAM_output_formats = ossl_parameter_names_storage + 312;

c_global const char *const OSSL_PKEY_PARAM_pad_mode = ossl_parameter_names_storage + 3528;

c_global const char *const OSSL_PKEY_PARAM_priv_key = ossl_parameter_names_storage + 4042;

c_global const char *const OSSL_PKEY_PARAM_properties = ossl_parameter_names_storage + 1599;

c_global const char *const OSSL_PKEY_PARAM_pub_key = ossl_parameter_names_storage + 4055;

c_global const char *const OSSL_PKEY_PARAM_rsa_a = ossl_parameter_names_storage + 3989;

c_global const char *const OSSL_PKEY_PARAM_rsa_b = ossl_parameter_names_storage + 3995;

c_global const char *const OSSL_PKEY_PARAM_rsa_bits = ossl_parameter_names_storage + 681;

c_global const char *const OSSL_PKEY_PARAM_rsa_coefficient = ossl_parameter_names_storage + 1722;

c_global const char *const OSSL_PKEY_PARAM_rsa_coefficient1 = ossl_parameter_names_storage + 1373;

c_global const char *const OSSL_PKEY_PARAM_rsa_coefficient2 = ossl_parameter_names_storage + 1390;

c_global const char *const OSSL_PKEY_PARAM_rsa_coefficient3 = ossl_parameter_names_storage + 1407;

c_global const char *const OSSL_PKEY_PARAM_rsa_coefficient4 = ossl_parameter_names_storage + 1424;

c_global const char *const OSSL_PKEY_PARAM_rsa_coefficient5 = ossl_parameter_names_storage + 1441;

c_global const char *const OSSL_PKEY_PARAM_rsa_coefficient6 = ossl_parameter_names_storage + 1458;

c_global const char *const OSSL_PKEY_PARAM_rsa_coefficient7 = ossl_parameter_names_storage + 1475;

c_global const char *const OSSL_PKEY_PARAM_rsa_coefficient8 = ossl_parameter_names_storage + 1492;

c_global const char *const OSSL_PKEY_PARAM_rsa_coefficient9 = ossl_parameter_names_storage + 1509;

c_global const char *const OSSL_PKEY_PARAM_rsa_d = ossl_parameter_names_storage + 25;

c_global const char *const OSSL_PKEY_PARAM_rsa_derive_from_pq = ossl_parameter_names_storage + 1015;

c_global const char *const OSSL_PKEY_PARAM_rsa_digest = ossl_parameter_names_storage + 1366;

c_global const char *const OSSL_PKEY_PARAM_rsa_digest_props = ossl_parameter_names_storage + 1599;

c_global const char *const OSSL_PKEY_PARAM_rsa_e = ossl_parameter_names_storage + 191;

c_global const char *const OSSL_PKEY_PARAM_rsa_exponent = ossl_parameter_names_storage + 2728;

c_global const char *const OSSL_PKEY_PARAM_rsa_exponent1 = ossl_parameter_names_storage + 2313;

c_global const char *const OSSL_PKEY_PARAM_rsa_exponent10 = ossl_parameter_names_storage + 2043;

c_global const char *const OSSL_PKEY_PARAM_rsa_exponent2 = ossl_parameter_names_storage + 2327;

c_global const char *const OSSL_PKEY_PARAM_rsa_exponent3 = ossl_parameter_names_storage + 2341;

c_global const char *const OSSL_PKEY_PARAM_rsa_exponent4 = ossl_parameter_names_storage + 2355;

c_global const char *const OSSL_PKEY_PARAM_rsa_exponent5 = ossl_parameter_names_storage + 2369;

c_global const char *const OSSL_PKEY_PARAM_rsa_exponent6 = ossl_parameter_names_storage + 2383;

c_global const char *const OSSL_PKEY_PARAM_rsa_exponent7 = ossl_parameter_names_storage + 2397;

c_global const char *const OSSL_PKEY_PARAM_rsa_exponent8 = ossl_parameter_names_storage + 2411;

c_global const char *const OSSL_PKEY_PARAM_rsa_exponent9 = ossl_parameter_names_storage + 2425;

c_global const char *const OSSL_PKEY_PARAM_rsa_factor = ossl_parameter_names_storage + 3303;

c_global const char *const OSSL_PKEY_PARAM_rsa_factor1 = ossl_parameter_names_storage + 2984;

c_global const char *const OSSL_PKEY_PARAM_rsa_factor10 = ossl_parameter_names_storage + 2741;

c_global const char *const OSSL_PKEY_PARAM_rsa_factor2 = ossl_parameter_names_storage + 2996;

c_global const char *const OSSL_PKEY_PARAM_rsa_factor3 = ossl_parameter_names_storage + 3008;

c_global const char *const OSSL_PKEY_PARAM_rsa_factor4 = ossl_parameter_names_storage + 3020;

c_global const char *const OSSL_PKEY_PARAM_rsa_factor5 = ossl_parameter_names_storage + 3032;

c_global const char *const OSSL_PKEY_PARAM_rsa_factor6 = ossl_parameter_names_storage + 3044;

c_global const char *const OSSL_PKEY_PARAM_rsa_factor7 = ossl_parameter_names_storage + 3056;

c_global const char *const OSSL_PKEY_PARAM_rsa_factor8 = ossl_parameter_names_storage + 3068;

c_global const char *const OSSL_PKEY_PARAM_rsa_factor9 = ossl_parameter_names_storage + 3080;

c_global const char *const OSSL_PKEY_PARAM_rsa_maskgenfunc = ossl_parameter_names_storage + 4071;

c_global const char *const OSSL_PKEY_PARAM_rsa_mgf1_digest = ossl_parameter_names_storage + 2780;

c_global const char *const OSSL_PKEY_PARAM_rsa_n = ossl_parameter_names_storage + 122;

c_global const char *const OSSL_PKEY_PARAM_rsa_primes = ossl_parameter_names_storage + 3907;

c_global const char *const OSSL_PKEY_PARAM_rsa_pss_saltlen = ossl_parameter_names_storage + 3770;

c_global const char *const OSSL_PKEY_PARAM_rsa_test_p1 = ossl_parameter_names_storage + 4076;

c_global const char *const OSSL_PKEY_PARAM_rsa_test_p2 = ossl_parameter_names_storage + 4080;

c_global const char *const OSSL_PKEY_PARAM_rsa_test_q1 = ossl_parameter_names_storage + 4084;

c_global const char *const OSSL_PKEY_PARAM_rsa_test_q2 = ossl_parameter_names_storage + 4088;

c_global const char *const OSSL_PKEY_PARAM_rsa_test_xp = ossl_parameter_names_storage + 4119;

c_global const char *const OSSL_PKEY_PARAM_rsa_test_xp1 = ossl_parameter_names_storage + 4075;

c_global const char *const OSSL_PKEY_PARAM_rsa_test_xp2 = ossl_parameter_names_storage + 4079;

c_global const char *const OSSL_PKEY_PARAM_rsa_test_xq = ossl_parameter_names_storage + 4122;

c_global const char *const OSSL_PKEY_PARAM_rsa_test_xq1 = ossl_parameter_names_storage + 4083;

c_global const char *const OSSL_PKEY_PARAM_rsa_test_xq2 = ossl_parameter_names_storage + 4087;

c_global const char *const OSSL_PKEY_PARAM_security_bits = ossl_parameter_names_storage + 2439;

c_global const char *const OSSL_PKEY_PARAM_security_category = ossl_parameter_names_storage + 1110;

c_global const char *const OSSL_PKEY_PARAM_slh_dsa_seed = ossl_parameter_names_storage + 953;

c_global const char *const OSSL_PKEY_PARAM_use_cofactor_ecdh = ossl_parameter_names_storage + 1164;

c_global const char *const OSSL_PKEY_PARAM_use_cofactor_flag = ossl_parameter_names_storage + 1164;

c_global const char *const OSSL_PROV_PARAM_buildinfo = ossl_parameter_names_storage + 3498;

c_global const char *const OSSL_PROV_PARAM_core_module_filename = ossl_parameter_names_storage + 1738;

c_global const char *const OSSL_PROV_PARAM_core_prov_name = ossl_parameter_names_storage + 2453;

c_global const char *const OSSL_PROV_PARAM_core_version = ossl_parameter_names_storage + 1754;

c_global const char *const OSSL_PROV_PARAM_drbg_trunc_digest = ossl_parameter_names_storage + 1526;

c_global const char *const OSSL_PROV_PARAM_dsa_sign_disabled = ossl_parameter_names_storage + 1182;

c_global const char *const OSSL_PROV_PARAM_ecdh_cofactor_check = ossl_parameter_names_storage + 706;

c_global const char *const OSSL_PROV_PARAM_hkdf_digest_check = ossl_parameter_names_storage + 748;

c_global const char *const OSSL_PROV_PARAM_hkdf_key_check = ossl_parameter_names_storage + 1545;

c_global const char *const OSSL_PROV_PARAM_hmac_key_check = ossl_parameter_names_storage + 2058;

c_global const char *const OSSL_PROV_PARAM_kbkdf_key_check = ossl_parameter_names_storage + 1770;

c_global const char *const OSSL_PROV_PARAM_kmac_key_check = ossl_parameter_names_storage + 2073;

c_global const char *const OSSL_PROV_PARAM_name = ossl_parameter_names_storage + 453;

c_global const char *const OSSL_PROV_PARAM_no_short_mac = ossl_parameter_names_storage + 2689;

c_global const char *const OSSL_PROV_PARAM_pbkdf2_lower_bound_check = ossl_parameter_names_storage + 27;

c_global const char *const OSSL_PROV_PARAM_rsa_pkcs15_pad_disabled = ossl_parameter_names_storage + 52;

c_global const char *const OSSL_PROV_PARAM_rsa_pss_saltlen_check = ossl_parameter_names_storage + 349;

c_global const char *const OSSL_PROV_PARAM_rsa_sign_x931_pad_disabled = ossl_parameter_names_storage + 0;

c_global const char *const OSSL_PROV_PARAM_security_checks = ossl_parameter_names_storage + 1786;

c_global const char *const OSSL_PROV_PARAM_self_test_desc = ossl_parameter_names_storage + 3778;

c_global const char *const OSSL_PROV_PARAM_self_test_phase = ossl_parameter_names_storage + 3654;

c_global const char *const OSSL_PROV_PARAM_self_test_type = ossl_parameter_names_storage + 3786;

c_global const char *const OSSL_PROV_PARAM_signature_digest_check = ossl_parameter_names_storage + 193;

c_global const char *const OSSL_PROV_PARAM_sshkdf_digest_check = ossl_parameter_names_storage + 746;

c_global const char *const OSSL_PROV_PARAM_sshkdf_key_check = ossl_parameter_names_storage + 1543;

c_global const char *const OSSL_PROV_PARAM_sskdf_digest_check = ossl_parameter_names_storage + 1034;

c_global const char *const OSSL_PROV_PARAM_sskdf_key_check = ossl_parameter_names_storage + 1802;

c_global const char *const OSSL_PROV_PARAM_status = ossl_parameter_names_storage + 3914;

c_global const char *const OSSL_PROV_PARAM_tdes_encrypt_disabled = ossl_parameter_names_storage + 371;

c_global const char *const OSSL_PROV_PARAM_tls13_kdf_digest_check = ossl_parameter_names_storage + 216;

c_global const char *const OSSL_PROV_PARAM_tls13_kdf_key_check = ossl_parameter_names_storage + 766;

c_global const char *const OSSL_PROV_PARAM_tls1_prf_digest_check = ossl_parameter_names_storage + 393;

c_global const char *const OSSL_PROV_PARAM_tls1_prf_ems_check = ossl_parameter_names_storage + 1053;

c_global const char *const OSSL_PROV_PARAM_tls1_prf_key_check = ossl_parameter_names_storage + 1072;

c_global const char *const OSSL_PROV_PARAM_version = ossl_parameter_names_storage + 139;

c_global const char *const OSSL_PROV_PARAM_x942kdf_key_check = ossl_parameter_names_storage + 1200;

c_global const char *const OSSL_PROV_PARAM_x963kdf_digest_check = ossl_parameter_names_storage + 605;

c_global const char *const OSSL_PROV_PARAM_x963kdf_key_check = ossl_parameter_names_storage + 1218;

c_global const char *const OSSL_RAND_PARAM_fips_approved_indicator = ossl_parameter_names_storage + 1818;

c_global const char *const OSSL_RAND_PARAM_generate = ossl_parameter_names_storage + 3663;

c_global const char *const OSSL_RAND_PARAM_max_request = ossl_parameter_names_storage + 3092;

c_global const char *const OSSL_RAND_PARAM_state = ossl_parameter_names_storage + 4001;

c_global const char *const OSSL_RAND_PARAM_strength = ossl_parameter_names_storage + 3672;

c_global const char *const OSSL_RAND_PARAM_test_entropy = ossl_parameter_names_storage + 2754;

c_global const char *const OSSL_RAND_PARAM_test_nonce = ossl_parameter_names_storage + 3314;

c_global const char *const OSSL_SIGNATURE_PARAM_add_random = ossl_parameter_names_storage + 1236;

c_global const char *const OSSL_SIGNATURE_PARAM_algorithm_id = ossl_parameter_names_storage + 2481;

c_global const char *const OSSL_SIGNATURE_PARAM_algorithm_id_params = ossl_parameter_names_storage + 626;

c_global const char *const OSSL_SIGNATURE_PARAM_context_string = ossl_parameter_names_storage + 1863;

c_global const char *const OSSL_SIGNATURE_PARAM_deterministic = ossl_parameter_names_storage + 2467;

c_global const char *const OSSL_SIGNATURE_PARAM_digest = ossl_parameter_names_storage + 1366;

c_global const char *const OSSL_SIGNATURE_PARAM_digest_size = ossl_parameter_names_storage + 2948;

c_global const char *const OSSL_SIGNATURE_PARAM_fips_approved_indicator = ossl_parameter_names_storage + 1818;

c_global const char *const OSSL_SIGNATURE_PARAM_fips_digest_check = ossl_parameter_names_storage + 203;

c_global const char *const OSSL_SIGNATURE_PARAM_fips_key_check = ossl_parameter_names_storage + 776;

c_global const char *const OSSL_SIGNATURE_PARAM_fips_rsa_pss_saltlen_check = ossl_parameter_names_storage + 349;

c_global const char *const OSSL_SIGNATURE_PARAM_fips_sign_check = ossl_parameter_names_storage + 3292;

c_global const char *const OSSL_SIGNATURE_PARAM_fips_sign_x931_pad_check = ossl_parameter_names_storage + 786;

c_global const char *const OSSL_SIGNATURE_PARAM_fips_verify_message = ossl_parameter_names_storage + 2088;

c_global const char *const OSSL_SIGNATURE_PARAM_instance = ossl_parameter_names_storage + 3681;

c_global const char *const OSSL_SIGNATURE_PARAM_kat = ossl_parameter_names_storage + 4091;

c_global const char *const OSSL_SIGNATURE_PARAM_message_encoding = ossl_parameter_names_storage + 1560;

c_global const char *const OSSL_SIGNATURE_PARAM_mgf1_digest = ossl_parameter_names_storage + 2780;

c_global const char *const OSSL_SIGNATURE_PARAM_mgf1_properties = ossl_parameter_names_storage + 1594;

c_global const char *const OSSL_SIGNATURE_PARAM_mu = ossl_parameter_names_storage + 4125;

c_global const char *const OSSL_SIGNATURE_PARAM_nonce_type = ossl_parameter_names_storage + 3325;

c_global const char *const OSSL_SIGNATURE_PARAM_pad_mode = ossl_parameter_names_storage + 3528;

c_global const char *const OSSL_SIGNATURE_PARAM_properties = ossl_parameter_names_storage + 1599;

c_global const char *const OSSL_SIGNATURE_PARAM_pss_saltlen = ossl_parameter_names_storage + 3770;

c_global const char *const OSSL_SIGNATURE_PARAM_signature = ossl_parameter_names_storage + 3508;

c_global const char *const OSSL_SIGNATURE_PARAM_test_entropy = ossl_parameter_names_storage + 2767;

c_global const char *const OSSL_SIGNATURE_PARAM_tls_version = ossl_parameter_names_storage + 2828;

c_global const char *const OSSL_SKEY_PARAM_algorithm_oid = ossl_parameter_names_storage + 1091;

c_global const char *const OSSL_SKEY_PARAM_algorithm_params = ossl_parameter_names_storage + 415;

c_global const char *const OSSL_SKEY_PARAM_alias = ossl_parameter_names_storage + 3336;

c_global const char *const OSSL_SKEY_PARAM_key_length = ossl_parameter_names_storage + 3347;

c_global const char *const OSSL_SKEY_PARAM_local_keyid = ossl_parameter_names_storage + 1577;

c_global const char *const OSSL_SKEY_PARAM_raw_bytes = ossl_parameter_names_storage + 3518;

c_global const char *const OSSL_STORE_PARAM_alias = ossl_parameter_names_storage + 3341;

c_global const char *const OSSL_STORE_PARAM_digest = ossl_parameter_names_storage + 1366;

c_global const char *const OSSL_STORE_PARAM_expect = ossl_parameter_names_storage + 3921;

c_global const char *const OSSL_STORE_PARAM_fingerprint = ossl_parameter_names_storage + 3104;

c_global const char *const OSSL_STORE_PARAM_input_type = ossl_parameter_names_storage + 3248;

c_global const char *const OSSL_STORE_PARAM_issuer = ossl_parameter_names_storage + 453;

c_global const char *const OSSL_STORE_PARAM_properties = ossl_parameter_names_storage + 1599;

c_global const char *const OSSL_STORE_PARAM_serial = ossl_parameter_names_storage + 3928;

c_global const char *const OSSL_STORE_PARAM_subject = ossl_parameter_names_storage + 3794;

c_fn int OSSL_PARAM_is_internal_name(const void * ptr) {
  return (uintptr_t)ptr - (uintptr_t)ossl_parameter_names_storage < (sizeof((ossl_parameter_names_storage)));
}

c_tu_end sourceTU

end OpenSSL.Crypto.CoreNames
