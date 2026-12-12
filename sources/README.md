# Sources

For proof work, start with the [literature guide](literature.md). Its sections map the published rules, known examples, and earlier collapse attempts to the open questions. Use the same citation keys in notes and papers. [BibTeX library](references.bib) · [Search log](search-log.md) · [Source-file checksums](checksums.md)

## Primary sources inspected

| Key | Source and access | What was read |
| --- | --- | --- |
| PENG26 | [Peng, Collapse and Separation in the System Fω Typability Hierarchy](https://hexagonmath.org/pdf/2612.01358v1) | Theorem 1.1, §§5–7 and the formalization guide. [Reading notes](peng26.md) · [Pinned Lean code](https://github.com/Galuisss/fomega-typability-lean/tree/2225cccf2680b0c17fd527a4fefc0938a7318b00) |
| GIR86 | [Girard, The system F of variable types, fifteen years later](https://www.sciencedirect.com/science/article/pii/0304397586900447/pdf) | The complete open PDF, including Appendix A.1 on pages 185–186. |
| BAKEL97 | [van Bakel, Liquori, Ronchi della Rocca, and Urzyczyn, Comparing Cubes of Typed and Type Assignment Systems](https://www.doc.ic.ac.uk/~svb/Research/Papers/APAL97.pdf) | The complete author-hosted PDF, especially the type-assignment rules and the F1/F2/Fomega cube on pages 267–303. |
| BAKEL94 | [Comparing Cubes, conference version](https://www.doc.ic.ac.uk/~svb/Research/Papers/LFCS94.pdf#page=8) | The proof of Theorem 2.8 on PDF p. 8 names the dependency-erasure result from GHR93. |
| TLCA12 | [TLCA Problem 12](https://tlca.di.unito.it/opltlca/opltlcasu19.html) | The original statement and its three listed references. |

## Other open full texts and pinned formal material

| Key | Source and access | What was read and what it establishes |
| --- | --- | --- |
| PISTONE15 | [Pistone, *On Proofs and Types in Second Order Logic*](https://perso.ens-lyon.fr/paolo.pistone/thesis.pdf) ([repository record](https://arcadia.sba.uniroma3.it/handle/2307/5024)) | Open thesis. Chapter 2, §2.4.1 treats Fω. Chapter 6, Theorem 6.2.1 gives a separate constraint-path test for nonnormalization. [Precise use for the two-bare question](literature.md#forced-type-constraints-and-two-bare-identity-uses) |
| REMYSF25 | [Rémy, chapter 4](https://pauillac.inria.fr/~remy/mpri/cours-sf.pdf#page=27) | Printed p. 69 gives the identity two incomparable polymorphic types in Curry-style System F. [Relation to C066](literature.md#incomparable-types-of-the-identity) |
| REMY25 | [Rémy, *Type systems for programming languages*](https://pauillac.inria.fr/~remy/mpri/cours-fomega.pdf) | Open version dated 17 December 2025. Chapter 7, §7.4.1, printed page 133, gives an explicit rank/index crosswalk: base kind rank 1, F¹ = System F, and alternate conventions may shift the index. It is a convention guide, not a collapse result. |
| Q010 | [Pinned #5 Lean artifact](https://github.com/mhenglein/TLCA-5-positive-recursive-types/blob/512e7fe7ff105e71fcb361ee328d7f988ece6deb/formal/Problem5/Work/Q010.lean) | Commit-pinned positive control. Q010 checks the numeral-family derivation for `(m-bar n-bar) K` for all natural `m,n`; its displayed Fomega proof uses constructor kinds `star` and `star -> star`. It does not prove TLCA12. |
| SW12 | [Srivathsan and Walukiewicz on finite completeness](https://www.labri.fr/perso/igw/Papers/igw-statman.pdf) | Sections 2 and 4 use βη-equivalence and finite models. [Comparison with the unary code test](../research/claims/C036.md). |
| MAL92 | [Malecki, doctoral thesis on System F](https://theses.fr/1992PA077261) | The national register gives Paris 7, 1992. Its abstract describes decidable typability for a class of System F terms. [RDF metadata and abstract](https://theses.fr/api/v1/export/rdf/1992PA077261) |
| MAL93 | [Małecki, restricted System F](https://www.persee.fr/doc/cras_0764-4442_1993_num_316_11_57180) | Page 1111 gives the grammar for F′. The paper addresses second-order typability. |
| Robinson65 | [Robinson, A Machine-Oriented Logic Based on the Resolution Principle](https://web.stanford.edu/class/linguist289/robinson65.pdf) | §5, printed pp. 32 and 34, gives the syntactic disagreement and occurrence test used for context in C107. |
| CambridgeL281718 | [Cambridge L28 notes, Lambda calculus](https://www.cl.cam.ac.uk/teaching/1718/L28/04-lambda-notes.pdf#page=6) | §1.5, printed p. 24, gives the Leibniz equality type used in C110. |
| KRI07 | [Krivine, A call-by-name lambda-calculus machine](https://www.irif.fr/~krivine/articles/lazymach.pdf) | The introduction and machine rules give the operational background for the F₁ weak-head check. |

[Subject expansion for a non-erasing redex](literature.md#rebuilding-a-non-erasing-redex) links Dudenhefner’s workshop paper [DUD24] and its Coq proof. It also pinpoints the difference between the intersection-type rule there and the single F₁ declaration needed in Q056.

## Historical correspondence inspected

- [Urzyczyn, Typability in F-omega, 29 September 1991](https://www.seas.upenn.edu/~sweirich/types/archive/1991/msg00054.html) records the rank-1 typing of 22K and says that no level-separating example was known then.
- URZ92mail identifies the Boston `fomega-short` draft about undecidability. [Urzyczyn, July 1992](https://www.engineering.upenn.edu/~sweirich/types/archive/1992/msg00095.html)
- KUC93 gives the index convention used in the 1993 correspondence. Kucan calls ordinary System F “F₂” and asks about separation above F₃. [Kucan, 5 February 1993](https://www.engineering.upenn.edu/~sweirich/types/archive/1993/msg00021.html)
- RDR93 reports a procedure that lowers some derivations to F₃ while preserving the raw term. The letter omits the occurrence restrictions. [Ronchi Della Rocca, 10 February 1993](https://www.engineering.upenn.edu/~sweirich/types/archive/1993/msg00026.html)

## Metadata or abstract only

| Key | Source and access | Limit |
| --- | --- | --- |
| URZ97 | [Urzyczyn, Type reconstruction in Fomega](https://www.cambridge.org/core/journals/mathematical-structures-in-computer-science/article/abs/type-reconstruction-in-f/09801F71EA74861186A4952410A2AE3F) | Cambridge abstract, DOI metadata, and page range. The article PDF was not available in the inspected session. |
| MAL97 | [Malecki, Proofs in system Fomega can be done in system Fomega-one](https://doi.org/10.1007/3-540-63172-0_46) | DOI metadata and abstract mirrors. The Springer chapter was not inspected in full. |
| GHR93 | [Giannini, Honsell, and Ronchi Della Rocca, Type inference](https://doi.org/10.3233/FI-1993-191-205) | The author’s announcement gives the conditional result. [Source recovery and comparison with issue 4](ghr93.md). |
| URZ93 | [Urzyczyn, Type reconstruction in Fω is undecidable](https://doi.org/10.1007/BFb0037122) | Conference version, pp. 418–432. |
| GRR91 | [Giannini and Ronchi Della Rocca, TACS 1991](https://doi.org/10.1007/3-540-54415-1_39) | Defines a stratification inside System F. [Comparison with the 1993 restriction](ghr93.md#two-other-uses-of-the-word-hierarchy). |
| GRR88 | [Giannini and Ronchi Della Rocca, Characterization of typings in polymorphic type discipline](https://doi.org/10.1109/LICS.1988.5101) | Urzyczyn's 1991 letter points to this earlier System F example. |

## Status and discovery pages

- [OpenTCS entry](https://www.opentcs.cc/problems/collapse-of-the-f-mega-typability-hierarchy/) restates the implication and labels its status Unverified. It explicitly says its status text follows the TLCA snapshot from July 21, 2014, so it is not evidence of a current resolution.
- [Theoretical Computer Science Stack Exchange discussion](https://cstheory.stackexchange.com/questions/51747/stratification-of-system-f%CF%89) is an informal lead only. It reports the same Malecki claim and the warning that Urzyczyn considered the proof incorrect. It is not used as proof evidence.
- [DBLP record for URZ97](https://dblp.org/rec/journals/mscs/Urzyczyn97) and [Crossref](https://api.crossref.org/works/10.1017/S0960129597002302) provide stable metadata.
- The [OpenAlex forward-citation query for MAL97](https://api.openalex.org/works?filter=cites:W43098297&per-page=100&select=id,title,publication_year,doi) returned one indexed citing work in the dated search: Pistone's 2015 thesis. The [GHR93 query](https://api.openalex.org/works?filter=cites:W82985438&per-page=100&select=id,title,publication_year,doi) returned 24 works, and the [URZ97 query](https://api.openalex.org/works?filter=cites:W2010240397&per-page=100&select=id,title,publication_year,doi) returned 31. These counts are search-time metadata and can change.

No third-party PDF was added to this repository. The source guide records links,
access level, exact locators, checksums for locally inspected open PDFs, and the
remaining verification boundary. See [checksums.md](checksums.md).

The [free-head literature note](literature.md#free-heads-normalization-and-forced-declarations) indexes GLT89, WEL94 and DUD21 by page and lemma. GR88 can be checked in the [LICS conference record](https://lics.siglog.org/1988/GianniniRonchidella-Characterizationoft.html).
