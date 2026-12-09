# The 1993 lowering theorem

Giannini, Honsell and Ronchi Della Rocca published *Type Inference: Some Results, Some Problems* in *Fundamenta Informaticae* 19(1–2), pp. 87–125. The 1993 author announcement states the conclusion. The published abstract and the bibliographies we could read omit the technical hypothesis. We have not verified the theorem number, its page, the exact predicate, or the correspondence of its rules with this formalization. [Journal DOI](https://doi.org/10.3233/FI-1993-191-205) · [Author’s announcement, 10 February 1993](https://www.engineering.upenn.edu/~sweirich/types/archive/1993/msg00026.html) · [Publisher’s issue abstract](https://journals.sagepub.com/doi/pdf/10.3233/FI-1993-193-401#page=1)

## What the author actually claimed

| Feature | Verified from the announcement |
|---|---|
| Input | A derivation D of A ⊢ M : a in Fₙ, with n > 3 in the exchange’s numbering. |
| Hypothesis | A condition on occurrences of type variables of order greater than 3 *in the derivation D*. The message sends the reader to the paper for its specification. |
| Output | An effective transformation produces a derivation of A′ ⊢ M : a′ in F₃. The pure subject M is identical. The basis A′ and result a′ may change. |
| Scope | The author labels collapse for all terms a conjecture and says the proof of the partial result cannot be applied to all derivations. |
| Index | Kucan identifies F₂ as ordinary System F. The target F₃ is one level above System F, the level TLCA calls F₁. The numbering alone does not identify the derivation rules. |

[Original question from Kucan](https://www.engineering.upenn.edu/~sweirich/types/archive/1993/msg00021.html) · [Ronchi Della Rocca’s reply](https://www.engineering.upenn.edu/~sweirich/types/archive/1993/msg00026.html) · [TLCA statement](https://tlca.di.unito.it/opltlca/opltlcasu19.html)

## Does it cover #4?

**Unknown.** Issue #4 fixes one constructor H of kind (★→★)→★ and starts with fully applied occurrences at closed, monomorphic unary arguments. A finite proof has finitely many observed occurrences; that fact supplies no information about the paper’s extra condition. In particular, we cannot infer that it permits repeated use, quantification over H, substituting a different constructor for H, or conversion between equivalent arguments. An abstract describing a restriction of *higher-order semi-unification* concerns the inference reduction; it does not state the hypothesis on D in the lowering theorem. [Issue 4](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/4) · [Restricted lowering audit](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/8)

| Test to apply to the original proof | Why it matters here |
|---|---|
| Is the restriction imposed on the initial syntax, a normalized derivation, or type schemes? | H can appear or disappear when a constructor redex contracts. |
| Which occurrences count under abstractions, instantiations and changes of basis? | A single quantified declaration can be instantiated at different bodies. |
| Is the predicate invariant under constructor β-conversion? | Our closed arguments λx.x and λx.(λy.y)x have different syntax and the same normal form. |
| May multiple instantiations of one declaration choose independently? | The #4 typing route must use one compatible declaration at each shared occurrence. |

These are tests for the missing source. Our checked [finite conversion result](../research/claims/C003.md) and [substitution result](../research/claims/C004.md) are independent of the historical theorem.

Three checked raw derivations now distinguish candidate readings of the historical condition. The first has just H I at the only high variable, with an ordinary g X elsewhere. The second uses one high declaration at two constructors that depend on a live proper type X. The third introduces a different high binder in the result of an instance and generates fresh closed inputs after substitution. For each, ask whether the printed occurrence test inspects the input at H, the body of its instance, and any new binder that appears there. Their Lean results are independent of GHR93. [One closed high input](../formal/FrontierResearch/Lowering/OpenFirstOrder.lean) · [Two high instances under X](../formal/FrontierResearch/Lowering/OrdinaryClientExamples.lean) · [Fresh inputs after substitution](../formal/FrontierResearch/Lowering/GrowingObservations.lean)

## Where the search reached

Checked on 8 December 2026.

| Source inspected | What it supplied |
|---|---|
| [Archived IOS Press article](https://web.archive.org/web/20210515212425/https://content.iospress.com/articles/fundamenta-informaticae/fi19-1-2-05) | The publisher’s original article record, bibliographic metadata, abstract and a login or purchase prompt. The current publisher and the archived record’s PDF link did not supply the article pages in this session. |
| [Torino research group’s own bibliographic record](https://web.archive.org/web/20060623133858/http://www.di.unito.it/~lambda/biblio/entry-Giannini-Honsell-Ronchi-FI-92.html) | The title, three authors, issue and page range. Its BibTeX key ends in FI-92 but the entry says 1993. It has no manuscript attachment. |
| [First author’s university publication record](https://www.di.unipmn.it/index.php/en/publications-en.html?pubid=135) | The department lists the exact article, volume and pages. The article record exposes no full-text link. |
| [University of Turin](https://iris.unito.it/handle/2318/110309) and [zbMATH Open, Zbl 0797.68026](https://zbmath.org/0797.68026) | Turin explicitly lists no associated file. The zbMATH summary restates the published abstract. |
| [OpenAlex record W82985438](https://api.openalex.org/works/W82985438), [Semantic Scholar](https://api.semanticscholar.org/graph/v1/paper/DOI:10.3233/FI-1993-191-205?fields=title,openAccessPdf) and [Unpaywall DOI lookup](https://unpaywall.org/products/api) | OpenAlex lists neither a PDF nor full-text XML. Semantic Scholar lists no open PDF URL. Unpaywall returned no open location. These are findings about these indexes. |
| [International ISSN Centre, digital preservation](https://publishers.issn.org/resource/ISSN/1875-8681) | The registry lists Portico and CLOCKSS coverage spanning 1993 and describes access as requiring authorization. These are journal holdings, not article pages. |
| [Paris ENS mathematics library, paper holdings](https://cfp.mathdoc.fr/library/19/etat/?electronique=&pcmath=true&positionne=True) | The row for print ISSN 0169-2968 lists volumes 16 (1992) through 74 (2006), covering volume 19. The row records no gap in that sequence. The library lists interlibrary lending among its services. Its rules allow it to supply copies to other institutions case by case. [ENS library services](https://www.math.ens.psl.eu/bibliotheque/services/) · [Library rules, p. 5](https://www.math.ens.psl.eu/wp-content/uploads/2021/07/reglement_interieur_bib_MathInfo_ENS.pdf#page=5) |

The volume contents PDF has a **different DOI** from the paper. It contains the article abstract; it cannot supply theorem numbers. A scan request can identify the article by *Fundamenta Informaticae*, vol. 19, combined issue 1–2, 1993, pp. 87–125, print ISSN 0169-2968, DOI 10.3233/FI-1993-191-205. Once the pages are accessible, record the theorem’s printed page and every definition it invokes, then try the four tests above. [Issue 8](https://github.com/mhenglein/TLCA-12-typability-hierarchy/issues/8)

An independent search found a second exact print lead. DTU’s library list gives volumes 2 (1978) through 19 (1993). The independent reader also found the article’s own ResearchGate record, which offers an author-copy request. Neither page provides the theorem text. [DTU holdings](https://www.imm.dtu.dk/library/journal_holdings/cst_all.htm) · [Article record at ResearchGate](https://www.researchgate.net/publication/351584752_Type_Inference_Some_Results_Some_Problems1)

On 9 December 2026 we verified a contemporary reference to the prepublication text. Urzyczyn’s TLCA 1993 paper, reference 7, identifies it as a 1992 manuscript forthcoming in *Fundamenta Informaticae*. Reference 22 is a different work, Urzyczyn’s own Boston University report BU-CS-92-014. Neither reference states the occurrence predicate. A second search of the Boston University repository, NCSTRL and CORE found no accessible manuscript. The verified public evidence therefore still stops at the author’s statement above. [Urzyczyn’s references 7 and 22](https://link.springer.com/chapter/10.1007/BFb0037122) · [Author’s statement](https://www.engineering.upenn.edu/~sweirich/types/archive/1993/msg00026.html)

A further search on 9 December reached Furio Honsell’s own university bibliography. It lists this article on pp. 87–126. The publisher’s DOI record gives pp. 87–125, which we use for the citation. The [Udine publication list](https://users.dimi.uniud.it/~furio.honsell/Papers/list-papers.html) links other papers as PostScript. We found the reference to this paper in the [complete bibliography](https://users.dimi.uniud.it/~furio.honsell/pubblicazioni.ps), without the article pages. [Publisher metadata](https://api.crossref.org/works/10.3233/FI-1993-191-205)

The French mathematics library catalogue also locates volume 19 at Bordeaux. Its print run spans volumes 9–47 and its listed gaps are in later volumes. The Italian union catalogue has a serial record. Exact-title searches of Polona, the Silesian Digital Library and the Polish Digital Libraries Federation returned zero records. HathiTrust and Internet Culturale stopped the public lookup at an access challenge. The theorem pages and the implication to Q004 remain unverified. [French print holdings](https://cfp.mathdoc.fr/periodique/5405/) · [Italian serial record](https://id.sbn.it/bid/PUV0024436) · [Polona title search](https://polona.pl/objects?page=0&size=24&sort=RELEVANCE&searchTab=metadata&criteria.title.exact=Type%20Inference%3A%20Some%20Results%2C%20Some%20Problems)

The first author’s Academia profile reproduces the abstract. The download controls beside other papers on that profile do not appear beside this entry. An article-specific document-delivery listing showed a price of US$19.90 on 9 December 2026. Its publicly readable page contains the abstract and a purchase offer. No purchase was made or copy delivered. [Author profile](https://unipmn.academia.edu/PaolaGiannini) · [Article delivery record](https://eurekamag.com/research/089/240/089240430.php)

Two contemporary sources narrow the search. In September 1991 Urzyczyn identified 22K as typable with rank-one constructors and asked for examples distinguishing higher levels. In July 1992 he advertised his own short Boston draft about undecidability under the name `fomega-short`. That filename belongs to Urzyczyn. His TLCA bibliography separately identifies the three-author GHR manuscript in reference 7. Neither source specifies the GHR occurrence test. [1991 message](https://www.engineering.upenn.edu/~sweirich/types/archive/1991/msg00054.html) · [1992 draft announcement](https://www.engineering.upenn.edu/~sweirich/types/archive/1992/msg00095.html) · [1993 bibliography](https://link.springer.com/chapter/10.1007/BFb0037122)

Małecki's accessible 1993 note treats a restricted second-order system F′. Her 1997 CSL chapter concerns the later claimed collapse. The publisher's preview covers its introduction. The TLCA editors flag the 1997 proof as incorrect. We found no statement of the GHR condition in the material available from these two works. [1993 note, p. 1111](https://www.persee.fr/doc/cras_0764-4442_1993_num_316_11_57180) · [1997 chapter](https://doi.org/10.1007/3-540-63172-0_46) · [TLCA editorial note](https://tlca.di.unito.it/opltlca/opltlcasu19.html)
