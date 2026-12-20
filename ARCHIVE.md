# Release and archive corrections

The last tagged software here is [v1.3.0](https://github.com/0thernes/erdos142-universal-cut-split-sa3/tree/f267d5778b378dc10f18eca9d1e214e062be088c). Cite the exact Git commit for changes on main after that tag. The revised [manuscript](paper/main.pdf), [source](paper/main.tex) and checks are unreleased corrections. They have no new DOI or timestamp claim.

## Version labels

The following version records reported 1.0.1 in the metadata examined in December 2026. Their deposited ZIPs identify different releases. Use the DOI, revision and ZIP digest together. Changing the repository template has no retroactive effect on these observations. [Zenodo documents the precedence of .zenodo.json](https://help.zenodo.org/docs/vcs/describe-software/zenodo-json/).

| Version DOI | Tag and commit | Files | SHA-256 of deposited ZIP |
|---|---|---:|---|
| [25338694](https://doi.org/10.5281/zenodo.25338694) | [v1.1.0](https://github.com/0thernes/erdos142-universal-cut-split-sa3/tree/1cf4a7c4f6f78403f854611c21f61b33878faf52) | 45 | b13e79382a1b63232b91d7c36be00a60cefdad4c45b8a185cd5655325fd44631 |
| [25348865](https://doi.org/10.5281/zenodo.25348865) | [v1.2.0](https://github.com/0thernes/erdos142-universal-cut-split-sa3/tree/5195ef3b32f7a000e8d7f89e19d9b8ff3cdddc3a) | 49 | b3d88b813a11e36fd62f24a4d15d99974935a58c7fc274b426eba904fc540d41 |
| [25352616](https://doi.org/10.5281/zenodo.25352616) | [v1.3.0](https://github.com/0thernes/erdos142-universal-cut-split-sa3/tree/f267d5778b378dc10f18eca9d1e214e062be088c) | 52 | 598657723d0be21dc3ab9027a8e3dc15e186a71fff67732403cced10aaf2977a |

For independent checking, hash the ZIP downloaded from each record. Inspect its ZIP comment for the revision, strip the single enclosing directory and compare the list of files and each file's bytes to the Git tree at the linked commit. The SHA-256 of a newly generated ZIP may differ.

## Historical evidence

* The [Software Heritage snapshot](https://archive.softwareheritage.org/swh:1:snp:9f1f05392873921f350d43fc8f065e1c4a036f97) referenced by the older template pointed main at ba6c59b5f2851b809a54116079e94c5de1daf6f3. It cannot identify all subsequent releases.
* The PDF, source bundle and timestamp response under [dist](dist/) are preserved historical files. The earlier PDF includes claims exceeding the proof scope. Use the [revised paper](paper/main.pdf) and [claims table](CLAIMS.md).
* Inspect the response with the command below. Its imprint is a114ce908c7a4e34c5038975bfbf5dab2aa5c42711fb6a3b0f2c9c8ff9c2a640. The v1.3.0 checksum file has SHA-256 d7458c2bf15455460bc99fcec1da8600e4804d713ba55f689d0d92e0b84b9389. The response establishes no timestamp for that manifest or current main. Reading a response alone does not validate a certificate chain.
* The [earlier verification log](VERIFICATION_RECEIPT.txt) includes a Rust pretty-printer error. Its replay and tamper-test results apply only to that earlier run. The [current instructions](REPLICATION.md) specify exactly which checks are reproducible from this tree.

~~~sh
openssl ts -reply -in dist/CHECKSUMS.sha256.tsr -text
git show f267d5778b378dc10f18eca9d1e214e062be088c:CHECKSUMS.sha256 | sha256sum
~~~
