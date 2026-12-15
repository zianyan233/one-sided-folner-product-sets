# Locked target · 15 December 2026

**Question 8.8**, §8.3, “Amenable groups,” in Bryna Kra, Joel Moreira, Florian K. Richter and Donald Robertson, *Infinite sumsets in sets with positive density*, Journal of the American Mathematical Society **37** (2024), no. 3, 637–682. [DOI 10.1090/jams/1030](https://doi.org/10.1090/jams/1030) · [arXiv:2206.01786](https://arxiv.org/abs/2206.01786). The [AMS journal text at NSF](https://par.nsf.gov/servlets/purl/10501685#page=44) carries the electronic publication date 11 August 2023. The journal PDF has SHA-256 `a9141b629d669a39c818673a660aec36110c3070071e3161a3c7d848c9f26492`. The [author manuscript](https://sites.math.northwestern.edu/~kra/papers/higher-sums.pdf#page=47) has the same wording.

## Statement

> Question 8.8. Let $G$ be an amenable group. Which of the assumptions (8.1), (8.2) on a sequence $(\Phi_N)_{N\in\Phi}$ of finite subsets of $G$ guarantee every $A\subset G$ satisfying (8.3) contains a product set $BC$ for infinite sets $B,C\subset G$?

The text is transcribed with mathematical notation in TeX, including the printed subscript $N\in\Phi$. The limits [on the preceding page](https://par.nsf.gov/servlets/purl/10501685#page=43) use positive integer indices. For each fixed $g$, (8.1) asks for $|\Phi_N g\cap\Phi_N|/|\Phi_N|\to1$ and (8.2) for $|\Phi_N\cap g\Phi_N|/|\Phi_N|\to1$. The condition (8.3) is $\limsup_N |A\cap\Phi_N|/|\Phi_N|>0$. Groups here are countable. The paper treats the finite case separately.

## Scope and search

The question concerns a single ordered rectangle. The existing dihedral project on Question 8.7 concerns two orders simultaneously and is excluded. I checked the supplied repository list and the available lane targets (07–10). There were no target files for 01–06 or 11–12 in the shared directory.

I searched the question number, the authors and the combinations “one-sided Følner sequences”, “left upper Banach density”, “infinite product sets”, “virtually FC” and “sumset conjecture” up to 15 December 2026. I found no prior resolution of the general one-sided question. Search coverage is incomplete and cannot certify priority.

* [Moreira–Richter–Robertson, Theorem 1.3 and §5](https://doi.org/10.4007/annals.2019.189.2.4) give the two-sided result. They also raise the one-sided question.
* [Charamaras–Mountakis, §6](https://doi.org/10.1017/fms.2024.155) considers ordered pairs from a single sequence and shifts. Such a restriction on the factors matters here.
* [Solutions to several problems on infinite sumset configurations](https://arxiv.org/abs/2610.39637) treats the general multi-summand theorem in abelian groups. [Infinite sumsets via model theory](https://arxiv.org/abs/2611.11543), introduction and §4, mentions 8.8 for the naturals and uses additional hypotheses on its systems. Neither gives the one-sided implication for arbitrary countably infinite amenable groups.

The search included the citing titles returned by OpenAlex for [the JAMS paper](https://openalex.org/W4376878199) and [the Annals paper](https://openalex.org/W2919772532). Two older results give important precedents. [Paterson, Lemma 3.1](https://msp.org/pjm/1979/84-2/pjm-v84-n2-p11-s.pdf#page=3) avoids one fixed difference. [Solecki, Theorem 5.1](https://doi.org/10.1007/s00039-005-0505-z) compares translation densities using the FC-index, and part (ii) already gives the sharpness example for the finite-index density bound. A density comparison alone leaves open whether a set contains a sparse infinite rectangle. The argument here controls all differences outside the FC-centre and the occupancy of its cosets.
