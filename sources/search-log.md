# Literature search log

Search date: 2026-12-08. Queries were run through the public web search tool,
Crossref's works API, DBLP pages, Cambridge Core, Springer and DOI landing
pages, and open author or repository copies. The search was bounded to the
exact problem, its cited papers, and forward-citation/title searches. A missing
hit is recorded as not found in this pass, not as proof of nonexistence.

| Query or route | Source consulted | Result |
| --- | --- | --- |
| TLCA Problem 12 Fomega F1 | TLCA HTML and printable PDF | Original statement, finite-constructor convention, and warning about Malecki's incorrect proof. |
| DOI 10.1016/0304-3975(86)90044-7 | ScienceDirect open PDF, DBLP, Crossref | Full Girard paper inspected. Appendix A.1 gives the p-ary connective-variable definition of F1, pages 185–186. |
| DOI 10.1017/S0960129597002302 | Cambridge Core abstract, DBLP, Crossref | URZ97 metadata and abstract verified. Full text not available in this pass. |
| DOI 10.1007/3-540-63172-0_46 | Springer DOI metadata, ResearchGate abstract mirror, Pascal-Francis record, Małecki bibliography in INRIA notes | Title, pages, abstract, elementary calculus, and claimed second-level collapse verified. Full chapter and failed step not verified. |
| Giannini Honsell Ronchi Della Rocca Fomega inference | Fundamenta Informaticae/SAGE abstract, University of Turin IRIS, Crossref, DBLP | Syntax-directed Fomega inference, principal schemes, higher-order semi-unification reduction, and conditional undecidability verified at abstract level. |
| Comparing Cubes Typed Type Assignment Systems | Author-hosted Imperial PDF, ScienceDirect abstract, Crossref | Full 1997 paper inspected. Rule-level Curry/Church distinction and F1,F2,F-prime,Fomega cube recovered. |
| Rémy Type systems for programming languages Fomega | Open INRIA PDF, version dated 2025-12-17 | Open course PDF downloaded and printed page 133, §7.4.1 inspected: base rank 1, F¹ = System F, and alternate indices may shift the first extension to F². |
| Pistone On Proofs and Types in Second Order Logic | Open thesis PDF and repository record | Open 2015 thesis downloaded. Chapter 2, §2.4.1, pages 51–54 and bibliography inspected; Urzyczyn 1997 and Małecki 1997 are background references, not a resolution of TLCA12. |
| Urzyczyn 1991 Typability in Fomega | Types mailing-list archive | Direct historical statement that 22K is typable at rank 1. |
| Ronchi Della Rocca 1993 Typing Power of Fomega | Types mailing-list archive | Direct historical statement of a constrained effective lowering from Fn to F3, with an explicit warning that it does not generalize to all derivations. |
| Urzyczyn Fomega F1 collapse; Malecki proof correction; Fomega typability hierarchy | OpenTCS, StackExchange, broad title searches | No newer primary resolution found. OpenTCS explicitly marks its status Unverified and dates its background to the 2014 TLCA snapshot. StackExchange is treated only as an informal lead. |
| OpenAlex forward query `filter=cites:W43098297` | OpenAlex works API, retrieved 2026-12-08 | `meta.count = 1`; the sole indexed citing work is Pistone 2015. Its open PDF was inspected at printed page 54 and contains background citations only. |
| OpenAlex forward query `filter=cites:W82985438` | OpenAlex works API, retrieved 2026-12-08 | `meta.count = 24`; title/metadata triage only, not a full-text review of all citing works. |
| OpenAlex forward query `filter=cites:W2010240397` | OpenAlex works API, retrieved 2026-12-08 | `meta.count = 31`; title/metadata triage only, not a full-text review of all citing works. |
| Exact-title forward searches | Crossref, Semantic Scholar, DBLP, and public web search, retrieved 2026-12-08 | Queries included `Proofs in system F-omega can be done in system F-omega-one`, `Type reconstruction in F-omega`, `Type inference: some results, some problems`, and `TLCA Problem 12 F-omega F1 collapse`. These searches supplied metadata and leads; no direct resolution was identified and no count was inferred from result pages. |
| Forward title and author searches | DBLP, Crossref, Semantic Scholar result pages | Found related cube and inference work above. No later paper directly resolving TLCA 12 was identified in this bounded pass. Counts are live and can change. |

## Search limits

The Types archive's 1993 chronological index links Kucan's original question [KUC93] to the terminology quoted in the reply [RDR93]. Kucan explicitly identifies F₂ with ordinary System F. Rémy's course bibliography (printed p. 228) also cites Małecki. It supplies a concrete example of material outside the single indexed OpenAlex citation. [Kucan's message](https://www.engineering.upenn.edu/~sweirich/types/archive/1993/msg00021.html) · [Rémy's notes](https://pauillac.inria.fr/~remy/mpri/cours-fomega.pdf)

Cambridge's article page exposed only the abstract without institutional
access. Springer exposed bibliographic metadata and the abstract via secondary
mirrors. DBLP's direct export request was blocked by an anti-bot challenge, so
its public record page was used instead. The search did not inspect private
author copies, paywalled full text, or unindexed proceedings. OpenAlex counts
are retrieval-time metadata; the `cites:` query was used for comparable counts,
not as a claim of complete coverage. No open full text of GHR93 was located in
the publisher or publication-list routes checked. These boundaries are
retained as open obligations in literature.md.

## GHR93 original-source search, 8 December 2026

The [standalone source audit](ghr93.md) records the 2021 IOS publisher page, the 2006 Torino group bibliography, open-text indexes and a verified print holding. The group’s 2006 Wayback entry was located from its author index and read in full. An exact-title search alone missed its older BibTeX identifier.

On 9 December 2026 the issue 8 search followed the earlier title as a 1992 manuscript through contemporary citations, the Boston University repository, historical NCSTRL records and CORE. Urzyczyn’s 1993 reference 7 identifies that manuscript. The search returned no theorem pages. The similarly cited BU-CS-92-014 is Urzyczyn’s report. [Bibliographic readback](ghr93.md) · [Contemporary references](https://link.springer.com/chapter/10.1007/BFb0037122)

A separate search checked the Udine coauthor bibliography, Italian and French serial catalogues, and exact-title searches of three Polish digital collections. The French catalogue records volume 19 at Bordeaux. None of the retrieved items contained the occurrence restrictions. The public HathiTrust and Internet Culturale routes stopped at access challenges. [Source-by-source findings](ghr93.md)

On 9 December an independent reader checked contemporary TYPES postings, the Małecki CSL publisher preview, an open 1993 note by Małecki, and the special issue's contents. The July 1992 FTP filename points to Urzyczyn's own draft. The special issue identifies the journal article at pp. 87–125. We found no preceding conference version or public text specifying the GHR restriction along these routes. [Primary evidence and cross-reference](ghr93.md)

On 9 December 2026, the TACS 1991 publisher abstract and the indexed introduction identify the *System F* stratification of Giannini and Ronchi Della Rocca. Gaboardi’s thesis traces a containment relation to their 1994 article. Two later publications citing GHR93, by Miquel and Abel, discuss erasure and explicit typing. The inspected passages contain no statement of the derivation restriction. [Passages and links](ghr93.md#two-other-uses-of-the-word-hierarchy)

The American Mathematical Society's digital journal index lists IOS subscription coverage of *Fundamenta Informaticae* from 1994. Its free Polish digital library entry is for *Fundamenta Mathematicae*, a different journal. The record for the 1993 article in Torino’s repository explicitly lists no attached file. [AMS journal list](https://mathscinet.ams.org/dmr/JournalList.html) · [Torino article record](https://iris.unito.it/handle/2318/110309)

On 9 December the ACM Guide identifier 10.5555/175469.175472 returned HTTP 404 in Crossref, OpenAlex and Semantic Scholar DOI lookups. The journal DOI resolved in Semantic Scholar. An Internet Archive title-and-year metadata query returned zero records. The Fatcat lookup timed out. The Utrecht GENTZEN working group's March 1993 list and the archived February TYPES exchange were inspected for the actual restriction. [Exact findings and scope](ghr93.md#article-identifiers-and-the-utrecht-working-group)

The open journal site at Episciences lists its volumes on two pages. On 9 December 2026 the oldest issue on the second page was volume 182, issue 3. The 1993 article is in volume 19. The separate Sage/CNPeReading article route displayed an access challenge. Neither supplied the theorem pages. [Episciences older issues](https://fi.episciences.org/browse/volumes/page/2) · [Journal DOI](https://doi.org/10.3233/FI-1993-191-205)

On 9 December 2026 the second author’s complete bibliography and selected-paper links were inspected separately. Item 13 on printed p. 2 confirms the article metadata with a one-page discrepancy in its end page. The GHR93 article has no entry in the selected list. The exact-title CiNii query returned zero. [Evidence, ranges and primary links](ghr93.md#honsells-own-paper-archive)

The HAL copy of Liquori’s 1996 Turin thesis and the Imperial author copy of the 1997 article both identify GHR93 Theorem 2.2.1 as dependency erasure. We searched OCR of HAL PDF pages 9–105 and 184–196 for the citation, hierarchy language and higher-order restrictions, then checked the relevant scanned pages directly. The recovered passages discuss erasure and the relationship between type-assignment systems. The journal’s current Episciences volume list and GSI's periodical record yielded no file for the 1993 article. [Exact locators and implications](ghr93.md#theorem-221-can-be-identified) · [Journal archive](https://fi.episciences.org/browse/volumes) · [GSI holdings](https://repository.gsi.de/record/20347/)

On 9 December 2026 we read the in-text GHR93 citations in the Edinburgh copy of Plotkin and in Kamareddine–Wells’s WoLLIC paper. The first points to ordinary polymorphic typability. The second explicitly identifies the cube comparison. The ISTEX DOI, title and print-ISSN searches returned zero for GHR93. A positive control found the 1997 Małecki chapter. [Pages, queries and consequences for #4](ghr93.md#the-cube-comparison-and-a-second-archive)

The UK catalogue check used title and ISSN queries plus readback by catalogue record ID. Oxford distinguishes the pre-1992 series from the continuation. The named UK online collections start in 1999. [Four catalogue records and their dates](ghr93.md#the-title-change-in-the-uk-serial-catalogues)

We checked the text of all 175 messages linked by the public 1993 TYPES index. Kucan’s question and the coauthor’s reply are the two relevant matches. The reply refers readers to the paper for the condition. The original theorem page, its exact hypothesis and coverage of #4 remain unverified. [Archive check and source links](ghr93.md#the-1993-types-exchange)

On 10 December we checked both ISSNs against HathiTrust's digitized-volume inventory. The print record lists 41 items, with a gap at the volume containing GHR93. The coauthors’ UPO and Udine institutional search pages returned HTTP 403 in this session, so they give no negative evidence about deposits. [Volume-level evidence and print leads](ghr93.md#hathitrusts-digitized-serial-holdings)

The AMS public lookup identifies the contemporary Mathematical Reviews entry as MR1270348 (95f:03024) and names its reviewer. The full review required institutional sign-in. Its public metadata confirm the article identity. The exact printed restriction remains open. [Search details and links](ghr93.md#the-mathematical-reviews-entry)

On 10 December we checked the Turin UNI-FIND record, Wells’s August 1993 draft (PDF p. 19), and Urzyczyn’s November 1993 FTP announcement. They distinguish two contemporaneous Urzyczyn references from the GHR article. No verified theorem page or occurrence predicate resulted. [References and comparison case](ghr93.md#the-1993-manuscripts-and-the-new-comparison-case)

On 10 December two readers checked Torino’s complete OAI-PMH technical-report, working-paper and preprint sets. The 15 pages contained 1,394 records, including four deleted headers. The remaining 1,390 records had no match for the article title terms or author trio. The DOI deposit’s old and current publisher routes also failed to return the printed pages. The exact occurrence restriction and the implication to #4 remain unknown. [Collection IDs, counts and query terms](ghr93.md#the-publisher-deposit-and-the-identity-case)

On 10 December 2026 we inspected the live Portico journal viewer and the University of Utah bibliography entry `Giannini:1993:TIS`. They verify the journal record and identify the special issue. The Portico session had no perpetual access to the content, and the Utah entry gives only journal-level links. The published occurrence predicate remains missing. [Record and links](ghr93.md#what-the-portico-archive-exposes)

On 11 December we checked a scan indexed under the correct volume and special issue. It contains Curien’s *Substitution up to Isomorphism*, pp. 51–85. The issue contents place Giannini, Honsell and Ronchi Della Rocca on pp. 87–125. This scan supplies no page of their article. [Scanned article](https://ncatlab.org/ufias2012/files/substitution.pdf) · [Special issue contents](https://www-old.sigmod.org/publications/dblp/db/journals/fuin/fuin19.html) · [Exact theorem search](ghr93.md)

On 11 December a fresh reader traced reference [2] of Małecki's 1993 note back to the LICS archive. We checked the title, venue and page range against the OCR for printed p. 1116. This identifies a separate 1988 work. For the free-head question we also checked the candidate axioms in Girard, Lafont and Taylor, Wells's Lemma 4.6, and Dudenhefner's Lemmas 17 and 22 with Remark 23. [Historical citation trace](ghr93.md#a-misleading-citation-on-page-1116) · [Proof uses and limits](literature.md#free-heads-normalization-and-forced-declarations)

## 12 December 2026

The original [publisher record](https://journals.sagepub.com/doi/10.3233/FI-1993-191-205) and the [1993 announcement](https://www.engineering.upenn.edu/~sweirich/types/archive/1993/msg00026.html) were rechecked. A second reader found no predicate in publicly indexed copies, references to the 1992 report, institutional records, or archived article pages. The [Turin record](https://iris.unito.it/handle/2318/110309) and [DBLP](https://dblp.org/rec/journals/fuin/GianniniHR93) gave no accessible manuscript. Access to the original full text remains unresolved. No inference about #4 follows from those failed searches.

Searching for later work led to [PENG26](peng26.md). We fetched the versioned PDF, checked its first theorem and repository link, inspected the [source rules](https://github.com/Galuisss/fomega-typability-lean/blob/2225cccf2680b0c17fd527a4fefc0938a7318b00/FomegaCollapse/Source.lean), and replayed the pinned project with Lean 4.36.0 and Nanoda. The [comparison proof](../bridge/README.md) checks how that result applies to the definitions in this repository.
