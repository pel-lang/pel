# Third-party notices

## Examples

The UTF-8 example follows [RFC 3629](https://www.rfc-editor.org/rfc/rfc3629.html).
The test inputs and expected outputs in `examples/chacha20/vectors.py` and
`examples/chacha20_neon/vectors.py` use the IETF test vectors from
[RFC 8439, sections 2.3.2 and 2.4.2](https://www.rfc-editor.org/rfc/rfc8439.html#section-2.3.2)
by Y. Nir and A. Langley. The following notice applies to those vectors
under [section 4 of the IETF Trust Legal Provisions](https://trustee.ietf.org/documents/trust-legal-provisions/tlp-5/).

Copyright (c) 2018 IETF Trust and the persons identified as authors of the
code. All rights reserved.

Redistribution and use in source and binary forms, with or without
modification, are permitted provided that the following conditions are
met:

1. Redistributions of source code must retain the above copyright notice,
   this list of conditions and the following disclaimer.

2. Redistributions in binary form must reproduce the above copyright
   notice, this list of conditions and the following disclaimer in the
   documentation and/or other materials provided with the distribution.

3. Neither the name of Internet Society, IETF or IETF Trust, nor the names
   of specific contributors, may be used to endorse or promote products
   derived from this software without specific prior written permission.

THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS
IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO,
THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR
PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT OWNER OR
CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL,
EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT LIMITED TO,
PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE, DATA, OR
PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY THEORY OF
LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT (INCLUDING
NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE OF THIS
SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.

## Proof examples and optional tools

`prover/theories/hl/corpus.py` generates the small proof examples checked
into this repository. Their theorem statements come from HOL Light. The
proofs are constructed in Python.

The optional exporter in `hol/hl/export.sh` fetches
[HOL Light](https://github.com/jrh13/hol-light/blob/37af947830f04a0dbd68b141b8148b63ae7c313c/LICENSE)
and [hol2dk](https://github.com/Deducteam/hol2dk/blob/d8654691b7064db548c8f56c75edf67c09ef59d8/LICENSE.txt).
Each link points to the license at the revision used by the exporter.
The source distribution excludes those checkouts and their exported proof
library. Building the preview and checking the tutorial require neither tool.
