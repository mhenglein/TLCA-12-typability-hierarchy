# Sources

This directory records the evidence used for TLCA Problem 12. The project
separates full text that was actually inspected from metadata and status pages.
The latter are leads or bibliographic evidence, not substitutes for a theorem
proof.

## Primary sources inspected

| Key | Source and access | What was read |
| --- | --- | --- |
| GIR86 | [Girard, The system F of variable types, fifteen years later](https://www.sciencedirect.com/science/article/pii/0304397586900447/pdf) | The complete open PDF, including Appendix A.1 on pages 185–186. |
| BAKEL97 | [van Bakel, Liquori, Ronchi della Rocca, and Urzyczyn, Comparing Cubes of Typed and Type Assignment Systems](https://www.doc.ic.ac.uk/~svb/Research/Papers/APAL97.pdf) | The complete author-hosted PDF, especially the type-assignment rules and the F1/F2/Fomega cube on pages 267–303. |
| TLCA12 | [TLCA Problem 12](https://tlca.di.unito.it/opltlca/opltlcasu19.html) | The original statement and its three listed references. |

## Other open full texts and pinned formal material

| Key | Source and access | What was read and what it establishes |
| --- | --- | --- |
| PISTONE15 | [Pistone, *On Proofs and Types in Second Order Logic*](https://perso.ens-lyon.fr/paolo.pistone/thesis.pdf) ([repository record](https://arcadia.sba.uniroma3.it/handle/2307/5024)) | Open 2015 doctoral thesis. Chapter 2, §2.4.1, pages 51–54 and the bibliography were inspected. It uses Urzyczyn 1997 and Małecki 1997 as background for Fomega; it does not repair or settle TLCA12. |
| REMY25 | [Rémy, *Type systems for programming languages*](https://pauillac.inria.fr/~remy/mpri/cours-fomega.pdf) | Open version dated 17 December 2025. Chapter 7, §7.4.1, printed page 133, gives an explicit rank/index crosswalk: base kind rank 1, F¹ = System F, and alternate conventions may shift the index. It is a convention guide, not a collapse result. |
| Q010 | [Pinned #5 Lean artifact](https://github.com/mhenglein/TLCA-5-positive-recursive-types/blob/512e7fe7ff105e71fcb361ee328d7f988ece6deb/formal/Problem5/Work/Q010.lean) | Commit-pinned positive control. Q010 checks the numeral-family derivation for `(m-bar n-bar) K` for all natural `m,n`; its displayed Fomega proof uses constructor kinds `star` and `star -> star`. It does not prove TLCA12. |

## Historical correspondence inspected

- [Urzyczyn, Typability in F-omega, 29 September 1991](https://www.seas.upenn.edu/~sweirich/types/archive/1991/msg00054.html) records the rank-1 typing of 22K and says that no level-separating example was known then.
- [Ronchi Della Rocca, Typing Power of F-omega, 10 February 1993](https://www.cis.upenn.edu/~bcpierce/types/archives/1993/msg00026.html) records a constrained effective lowering from Fn to F3 and explicitly says that it does not generalize to all derivations.

## Metadata or abstract only

| Key | Source and access | Limit |
| --- | --- | --- |
| URZ97 | [Urzyczyn, Type reconstruction in Fomega](https://www.cambridge.org/core/journals/mathematical-structures-in-computer-science/article/abs/type-reconstruction-in-f/09801F71EA74861186A4952410A2AE3F) | Cambridge abstract, DOI metadata, and page range. The article PDF was not available in the inspected session. |
| MAL97 | [Malecki, Proofs in system Fomega can be done in system Fomega-one](https://doi.org/10.1007/3-540-63172-0_46) | DOI metadata and abstract mirrors. The Springer chapter was not inspected in full. |
| GHR93 | [Giannini, Honsell, and Ronchi Della Rocca, Type inference](https://doi.org/10.3233/FI-1993-191-205) | Abstract and bibliographic record. It is relevant to syntax-directed Fomega inference, not a resolution of the collapse conjecture. |
| BAKEL97-ABS | [Journal record for BAKEL97](https://doi.org/10.1016/S0168-0072(96)00036-X) | Abstract confirms the type-assignment cube, strong normalization, and the typed/type-assignment distinction. |

## Status and discovery pages

- [OpenTCS entry](https://www.opentcs.cc/problems/collapse-of-the-f-mega-typability-hierarchy/) restates the implication and labels its status Unverified. It explicitly says its status text follows the TLCA snapshot from July 21, 2014, so it is not evidence of a current resolution.
- [Theoretical Computer Science Stack Exchange discussion](https://cstheory.stackexchange.com/questions/51747/stratification-of-system-f%CF%89) is an informal lead only. It reports the same Malecki claim and the warning that Urzyczyn considered the proof incorrect. It is not used as proof evidence.
- [DBLP record for URZ97](https://dblp.org/rec/journals/mscs/Urzyczyn97) and [Crossref](https://api.crossref.org/works/10.1017/S0960129597002302) provide stable metadata.
- The [OpenAlex forward-citation query for MAL97](https://api.openalex.org/works?filter=cites:W43098297&per-page=100&select=id,title,publication_year,doi) returned one indexed citing work in the dated search: Pistone's 2015 thesis. The [GHR93 query](https://api.openalex.org/works?filter=cites:W82985438&per-page=100&select=id,title,publication_year,doi) returned 24 works, and the [URZ97 query](https://api.openalex.org/works?filter=cites:W2010240397&per-page=100&select=id,title,publication_year,doi) returned 31. These counts are search-time metadata and can change.

No third-party PDF was added to this repository. The source guide records links,
access level, exact locators, checksums for locally inspected open PDFs, and the
remaining verification boundary. See [checksums.md](checksums.md).
