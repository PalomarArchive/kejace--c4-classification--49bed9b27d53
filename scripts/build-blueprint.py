#!/usr/bin/env python3 -I
"""
Build the c4-classification hgraph blueprint.

Generates:
  site/blueprint/index.html
  site/blueprint/figures.json
  site/blueprint/c4/{project,graph,data,extrefs,coverage,proof-provenance,
                      current-proof-provenance,proof-source-resolutions}.json
  site/blueprint/c4/chapters/{0..N}.json

Run:  python3 scripts/build-blueprint.py
"""
import hashlib, json, subprocess, sys, textwrap
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BP = ROOT / "site" / "blueprint"
PRJ = BP / "c4"

# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------

def mk_id(label: str) -> str:
    return hashlib.sha256(label.encode()).hexdigest()[:12]

THEME = {
    "accent": "#1e3a5f",
    "accentDark": "#12253d",
    "gradientFrom": "#eaf1fa",
    "gradientTo": "#f0f4fc",
    "pillBg": "#eaf1fa",
    "pillText": "#1e3a5f",
}

MACROS = {
    r"\K": r"\mathbb{K}",
    r"\Z": r"\mathbb{Z}",
    r"\PolyMA": r"\mathrm{PolyMA}",
    r"\GA": r"\mathrm{GA}",
    r"\declsim": r"\sim_{\mathrm{decl}}",
    r"\ptsim": r"\sim_{\mathrm{pt}}",
    r"\Tri": r"\mathrm{Tri}",
    r"\supp": r"\mathrm{supp}",
    r"\sBKP": r"\mathrm{sBKP}",
    r"\IrrClass": r"\mathrm{IrrClass}",
}

# ---------------------------------------------------------------------------
# Statement definitions
# 57 conceptual statements across 9 chapters.
# Each entry: (chapter_idx, label, kind, title, body, lean_names, deps)
# lean_names: list of (name, file) pairs
# deps: list of labels this entry uses
# ---------------------------------------------------------------------------

LEAN_FILES = {
    "MultiAffine": "Challenge.lean",
    "GenericAgree": "Challenge.lean",
    "PolyMA": "Challenge.lean",
    "U0DeclStep": "Challenge.lean",
    "U0DeclEquiv": "Challenge.lean",
    "IrrClass": "Challenge.lean",
    "IrrRep": "Challenge.lean",
    "irrPoly": "Challenge.lean",
    "IrrRep.Valid": "Challenge.lean",
    "HomDeclRep": "Challenge.lean",
    "GaugeRelG": "Challenge.lean",
    "Initial": "Challenge.lean",
    "Initial.Agree": "Challenge.lean",
    "Initial.EightSlopeRegular": "Challenge.lean",
    "o2_irrClass_unconditional": "IntegrableSystems/Classification/CubeTypeO2MainProof.lean",
    "o2_main_decl": "IntegrableSystems/Classification/CubeTypeO2MainProof.lean",
    "irrRepRegime": "IntegrableSystems/Classification/O2SolutionTheory/Summary.lean",
    "irrRepRegime_eq_genuinelyIntegrable_iff": "IntegrableSystems/Classification/O2SolutionTheory/Summary.lean",
    "o2_irrRep_exists_sol3D": "IntegrableSystems/Classification/O2SolutionTheory/Summary.lean",
    "o2_solution_theory_summary": "IntegrableSystems/Classification/O2SolutionTheory/Summary.lean",
    "exists_nonvanishing_sol3D_of_agreeingBinom": "IntegrableSystems/Classification/O2SolutionTheory/Summary.lean",
    "IsLatticeSol3D": "IntegrableSystems/Classification/O2SolutionTheory/Basic.lean",
    "IsLatticeSol4D": "IntegrableSystems/Classification/O2SolutionTheory/Basic.lean",
    "isLatticeSol3D_u0MiwaPoly_exp": "IntegrableSystems/Classification/O2SolutionTheory/MiwaBKPSolutions.lean",
    "isLatticeSol3D_u0AffPoly_iff_affOp": "IntegrableSystems/Classification/O2SolutionTheory/AffineSolutions.lean",
    "isLatticeSol3D_u0EdgeQuad_iff_darboux": "IntegrableSystems/Classification/O2SolutionTheory/EdgeQuadricSolutions.lean",
    "isLatticeSol3D_sBKP0_mobius_iff": "IntegrableSystems/Classification/O2SolutionTheory/SchwarzianBKPSolutions.lean",
    "residual_unconditional": "IntegrableSystems/Classification/CubeTypeO2ResidualRDs.lean",
    "rds_unconditional": "IntegrableSystems/Classification/CubeTypeO2ResidualRDs.lean",
    "conjS": "IntegrableSystems/Classification/CubeTypeO2ConjSProof.lean",
    "conjS1": "IntegrableSystems/Classification/CubeTypeO2ConjSProof.lean",
    "thm5_input": "IntegrableSystems/JetHierarchy/Kernels.lean",
    "thm12_input": "IntegrableSystems/JetHierarchy/Level.lean",
    "rankOne_grad_of_genericAgree": "IntegrableSystems/JetHierarchy/Basic.lean",
    "exists_normN_of_regJet": "IntegrableSystems/JetHierarchy/Basic.lean",
    "eq_of_agree": "IntegrableSystems/JetHierarchy/Basic.lean",
    "KerA2": "IntegrableSystems/JetHierarchy/Kernels.lean",
    "KerAHi": "IntegrableSystems/JetHierarchy/Kernels.lean",
    "KerB2": "IntegrableSystems/JetHierarchy/Kernels.lean",
    "KerBHi": "IntegrableSystems/JetHierarchy/Kernels.lean",
    "eq_zero_of_mem_levelIdeal_pow_three": "IntegrableSystems/JetHierarchy/Level.lean",
    "exists_w2Poly_of_mem": "IntegrableSystems/JetHierarchy/Level.lean",
    "PairKer2": "IntegrableSystems/JetHierarchy/Level.lean",
    "genericAgree_iff_guardedNF": "IntegrableSystems/Classification/CubeTypeMixedContentGuard.lean",
    "o2_pt_irr_coverage": "IntegrableSystems/Classification/O2Pt/PtMain.lean",
    "o2_pt_irr_separation": "IntegrableSystems/Classification/O2Pt/PtMain.lean",
    "o2_pt_main_coverage": "IntegrableSystems/Classification/O2Pt/PtMain.lean",
}

def lean_entry(short_name: str, ns_prefix: str = "") -> dict:
    """Build a lean dict entry for data.json entries."""
    name = f"{ns_prefix}{short_name}" if ns_prefix else short_name
    f = LEAN_FILES.get(short_name, "IntegrableSystems/Classification/CubeTypeO2MainProof.lean")
    return {"name": name, "status": "lean_ok", "file": f, "code": ""}

NS_CUBE = "IntegrableSystems.CubeType."
NS_SOL  = "IntegrableSystems.CubeType.O2SolutionTheory."
NS_IRR  = "IntegrableSystems.CubeType.O2SepIrr."
NS_THST = "IntegrableSystems.CubeType.O2Thm5Statement."
NS_JET  = "IntegrableSystems.JetHierarchy."
NS_MAIN = "IntegrableSystems.CubeType.O2MainProof."
NS_CONJ = "IntegrableSystems.CubeType.O2ConjS."
NS_RDS  = "IntegrableSystems.CubeType.O2ResidualRDs."

CHAPTERS_META = [
    "Introduction",
    "Setting, Consistency, and Equivalences",
    "Structural Reductions",
    "Normal Forms and Rank Geometry",
    "Phase 1 — Regular Diagonal Roots",
    "Phase 2 — Regular Level Data",
    "Phase 3 — Schwarzian BKP",
    "Residual Singular Case",
    "Solution Theory",
]

# Format: (chapter_idx, label, kind, title, body_tex, [(short_name, ns)], [dep_labels])
STMTS = [
    # =========================================================================
    # Chapter 0: Introduction
    # =========================================================================
    (0, "def:polyMA",
     "definition", "Multiaffine cube rule (PolyMA)",
     r"A polynomial $P \in \mathbb{K}[x_0,\ldots,x_7]$ is \emph{multiaffine} "
     r"($P \in \mathrm{PolyMA}$) if $\deg_{x_i} P \le 1$ for every $i \in \{0,\ldots,7\}$.",
     [("PolyMA", NS_CUBE)], []),

    (0, "def:genericAgree",
     "definition", "Generic four-cube agreement (GenericAgree)",
     r"A function $Q : (\mathbb{K}^8 \to \mathbb{K})$ \emph{generically agrees} around the "
     r"four-cube if there exists a nonzero polynomial $g \in \mathbb{K}[z_0,\ldots,z_{10}]$ such "
     r"that for every $z$ with $g(z) \ne 0$ the eight slopes are nonzero and all four top-corner "
     r"evaluations coincide.",
     [("GenericAgree", NS_CUBE)], []),

    (0, "def:initial",
     "definition", "Initial data and four-cube computation",
     r"An \emph{Initial} datum consists of 11 values $(x, x_1, x_2, x_3, x_4, x_{12}, x_{13}, "
     r"x_{14}, x_{23}, x_{24}, x_{34}) \in \mathbb{K}^{11}$.  Given a multiaffine rule $Q$, one "
     r"solves four face equations to obtain $x_{123}, x_{124}, x_{134}, x_{234}$, then four more "
     r"to get the four top-corner candidates $x_{1234}^{(1)},\ldots,x_{1234}^{(4)}$.  "
     r"\emph{Agree} holds when all four agree.",
     [("Initial", NS_CUBE), ("Initial.Agree", NS_CUBE), ("Initial.EightSlopeRegular", NS_CUBE)],
     ["def:polyMA"]),

    (0, "def:irrClass",
     "definition", "Irreducible classification target (IrrClass)",
     r"$\mathrm{IrrClass}(R)$ holds if $R$ is $\declsim$-equivalent (via $\mathrm{U0DeclEquiv}$) "
     r"to the evaluation polynomial of some valid $a : \mathrm{IrrRep}(\mathbb{K})$.",
     [("IrrClass", NS_THST)], ["def:declEquiv", "def:irrRep"]),

    (0, "thm:main_uncond",
     "theorem", "Unconditional classification of irreducible cube rules",
     r"Over any algebraically closed field $\mathbb{K}$ of characteristic zero: "
     r"every multiaffine, irreducible, full-support polynomial $R$ satisfying $\mathrm{GenericAgree}(\mathrm{eval}_R)$ "
     r"lies in $\mathrm{IrrClass}(R)$. "
     r"That is, it is $\declsim$-equivalent to one of the five explicit irreducible normal-form families.",
     [("o2_irrClass_unconditional", NS_MAIN)],
     ["def:polyMA", "def:genericAgree", "def:irrClass", "def:declEquiv", "def:irrRep"]),

    (0, "thm:o2_main_decl",
     "theorem", "Full O2-decl classification theorem",
     r"Over any algebraically closed field $\mathbb{K}$ of characteristic zero, the multiaffine "
     r"generically agreeing 3D cube equations are classified up to $\declsim$ by "
     r"$\mathrm{O2List}(\mathrm{IrrList})$ with full soundness and sharp separation.",
     [("o2_main_decl", NS_MAIN)],
     ["thm:main_uncond", "thm:guarded_complete"]),

    (0, "thm:sol_summary",
     "theorem", "Unified O2 solution theory",
     r"For every $R$ in $\mathrm{O2List}(\mathrm{IrrList})$ over an algebraically closed field "
     r"$\mathbb{K}$ of characteristic zero there exists a global $\mathbb{Z}^3$ lattice solution.  "
     r"The five linearizable families admit explicit Darboux/log-linear general solutions; Miwa/BKP "
     r"and Schwarzian BKP are genuinely non-linearizable and admit soliton/cross-ratio solutions.",
     [("o2_solution_theory_summary", NS_SOL)],
     ["thm:o2_main_decl", "thm:irrRepRegime", "thm:sol_lin_complete", "thm:sol_int_complete"]),

    # =========================================================================
    # Chapter 1: Setting, Consistency, and Equivalences
    # =========================================================================
    (1, "def:declEquiv",
     "definition", "Declared equivalence (U0DeclEquiv)",
     r"$\declsim$ is the equivalence relation on multiaffine functions generated by: "
     r"(i) nonzero scalar rescaling; "
     r"(ii) common pole-avoiding Möbius transformation ($\mathrm{GaugeRelG}$); "
     r"(iii) the direction reversal $f \mapsto f \circ \sigma_2$; "
     r"(iv) admissible checkerboard twist.",
     [("U0DeclStep", NS_CUBE), ("U0DeclEquiv", NS_CUBE), ("GaugeRelG", NS_CUBE)],
     ["def:polyMA"]),

    (1, "thm:ga_poly_criterion",
     "theorem", "Exact polynomial criterion for GenericAgree",
     r"For a multiaffine polynomial $P$ over an infinite field, $\mathrm{GenericAgree}(\mathrm{eval}_P)$ "
     r"holds if and only if the resultant-based polynomial discriminant $\Delta(P)$ is nonzero as a "
     r"polynomial, i.e.\ the top-corner locus is a Zariski-open condition on 11-dimensional initial data.",
     [], ["def:genericAgree", "def:initial"]),

    (1, "prop:gauge_sym",
     "proposition", "Soundness of declared equivalence",
     r"If $Q \declsim Q'$ and $Q$ satisfies $\mathrm{GenericAgree}$, then so does $Q'$.  "
     r"Moreover the classes form a group action by $\mathrm{U0DeclStep}$ generators on the set of "
     r"multiaffine generically agreeing functions.",
     [], ["def:declEquiv", "def:genericAgree"]),

    (1, "def:pt",
     "definition", "Point-transformation equivalence ($\\sim_{\\mathrm{pt}}$)",
     r"The \emph{autonomous point-transformation} equivalence $\ptsim$ on multiaffine cube rules "
     r"is the coarsening of $\declsim$ that additionally collapses level twists and non-resonant "
     r"constant shifts while keeping all remaining moduli separated.",
     [], ["def:declEquiv"]),

    (1, "thm:pt_sound",
     "theorem", "Soundness and sharp separation of $\\sim_{\\mathrm{pt}}$",
     r"$\ptsim$ is sound: every $\ptsim$-class contains at most one element of the irreducible "
     r"normal-form list up to scalar. The quotient collapses Schwarzian BKP level twists "
     r"$\sBKP^\gamma$ ($\gamma \in \mathrm{GL}_2$) to a single class and merges the affine families "
     r"while keeping all other irreducible moduli separated.",
     [("o2_pt_irr_coverage", NS_CUBE[:-1]), ("o2_pt_irr_separation", NS_CUBE[:-1])],
     ["def:pt", "def:irrRep"]),

    # =========================================================================
    # Chapter 2: Structural Reductions
    # =========================================================================
    (2, "thm:mixed_obstruction",
     "theorem", "Obstruction to homogeneous representatives",
     r"An irreducible multiaffine polynomial $R$ satisfying $\mathrm{GenericAgree}$ cannot have "
     r"mixed degree unless it factors into a product of a linear content factor and a homogeneous "
     r"part.  In particular, every full-support irreducible GA rule is homogeneous.",
     [], ["def:polyMA", "def:genericAgree"]),

    (2, "lem:content_degree",
     "lemma", "Content degree bound ($\\le 4$)",
     r"For a multiaffine polynomial $P$ on $\{0,\ldots,7\}$ with generic agreement over an "
     r"infinite field, the total degree of any multiaffine content factor divides into the cube "
     r"with degree at most 4.",
     [], ["def:polyMA", "def:genericAgree"]),

    (2, "thm:mixed_ga",
     "theorem", "Generic agreement of content products",
     r"Let $P = A \cdot R$ where $A$ is a multiaffine content factor and $R$ is a remaining "
     r"factor.  Then $P$ satisfies $\mathrm{GenericAgree}$ if and only if $R$ satisfies "
     r"$\mathrm{GenericAgree}$ and $A$ satisfies a compatible \emph{kernel-guard} condition "
     r"($\mathrm{KernelGuard}$).",
     [("genericAgree_iff_guardedNF", NS_CUBE)],
     ["def:genericAgree", "lem:content_degree"]),

    (2, "def:guardedNF",
     "definition", "Guarded normal form (GuardedNF)",
     r"A polynomial $P$ is in \emph{guarded normal form} if it is either (a) irreducible and "
     r"full-support, or (b) a product $A \cdot R$ where $A$ is a linear or low-degree multiaffine "
     r"content kernel and $R$ is an irreducible GA polynomial, with explicit \emph{support guards} "
     r"controlling the kernel–rule interaction.",
     [], ["def:polyMA", "def:genericAgree"]),

    (2, "thm:twisted_classes",
     "theorem", "Twisted classes and pole-richness",
     r"Every multiaffine generically agreeing polynomial $P$ with a checkerboard-twist symmetry "
     r"$P((-f_j)) = \varepsilon P(f)$ is pole-rich: its orbit under $\declsim$ contains a "
     r"cubePull of a homogeneous representative.  Conversely, every pole-rich class contains a "
     r"unique (up to scalar) checkerboard-symmetric representative.",
     [], ["def:declEquiv"]),

    (2, "thm:guarded_complete",
     "theorem", "Complete classification of the reducible and non-full-support sector",
     r"Over an algebraically closed field of characteristic zero, every multiaffine generically "
     r"agreeing polynomial is $\declsim$-equivalent to a member of the guarded normal-form list: "
     r"the irreducible full-support sector (classified by $\mathrm{IrrClass}$) times the "
     r"reducible/partial-support sector (classified by explicit kernel guards and content factors).",
     [], ["thm:main_uncond", "thm:mixed_ga", "def:guardedNF"]),

    (2, "prop:var_support",
     "proposition", "Full-support forced by irreducibility",
     r"An irreducible multiaffine polynomial $R$ satisfying $\mathrm{GenericAgree}(\mathrm{eval}_R)$ "
     r"necessarily has $R.\mathrm{vars} = \{0,\ldots,7\}$ (full support): no variable can be absent "
     r"without contradicting irreducibility and generic four-cube consistency.",
     [], ["def:polyMA", "def:genericAgree"]),

    # =========================================================================
    # Chapter 3: Normal Forms and Rank Geometry
    # =========================================================================
    (3, "def:irrRep",
     "definition", "Irreducible normal-form constructors (IrrRep)",
     r"The inductive type $\mathrm{IrrRep}(\mathbb{K})$ has five families: "
     r"$\mathrm{hom}(\mathrm{Miwa}\ r)$, $\mathrm{hom}(\mathrm{edge}\ r)$, $\mathrm{hom}(\mathrm{affine}\ p\,q\,r)$, "
     r"$\mathrm{ess}(p,q,r)$ (essential inhomogeneous affine), $\mathrm{excEdge}$ (exceptional edge-quadric), "
     r"$\mathrm{binom}(i,\kappa)$ ($7$ agreeing quartic binomials), and $\mathrm{sbkp}(\gamma)$ "
     r"(Schwarzian BKP level twist).  Each has explicit validity conditions ($\mathrm{IrrRep.Valid}$).",
     [("IrrRep", NS_IRR), ("irrPoly", NS_IRR), ("IrrRep.Valid", NS_IRR),
      ("HomDeclRep", NS_CUBE)],
     ["def:polyMA"]),

    (3, "thm:sep",
     "theorem", "Consistency and separation of the irreducible list",
     r"Every member of $\mathrm{IrrList}(\mathbb{K})$ satisfies $\mathrm{GenericAgree}$, and "
     r"no two distinct members are $\declsim$-equivalent: the list is both sound and complete "
     r"for the irreducible full-support sector.",
     [], ["def:irrRep", "def:genericAgree", "def:declEquiv"]),

    (3, "prop:prod_merge",
     "proposition", "Product merge",
     r"Two multiaffine polynomial $A, B$ with $\mathrm{supp}(A) \cup \mathrm{supp}(B) = \{0,\ldots,7\}$ "
     r"and complementary supports $\mathrm{supp}(A) \cap \mathrm{supp}(B) = \emptyset$ satisfy: "
     r"$\mathrm{GenericAgree}(\mathrm{eval}_{AB})$ iff $A$ is constant on its complement and "
     r"$B$ is constant on its complement, and their product is a valid quartic binomial.",
     [], ["def:irrRep", "def:genericAgree"]),

    (3, "def:fourRegimes",
     "definition", "Four classification regimes",
     r"The \emph{level subspace} $\mathcal{L}$ is the affine hyperplane $\{x_0 + \cdots + x_7 = 0\}$.  "
     r"A multiaffine GA polynomial $R$ is classified by which vanishing order it has along $\mathcal{L}$: "
     r"\emph{regular} (order 0, treated by Theorem 5), "
     r"\emph{level-regular} (order 1 with nonzero level derivative, treated by Theorem 12), "
     r"\emph{type-$(\alpha)$} (order $\ge 2$, treated by Conjecture S), or "
     r"\emph{residual} (remaining singular cases).",
     [], ["def:polyMA", "def:genericAgree"]),

    (3, "def:tri",
     "definition", "Rank-two tri-stratum $\\Tri(P)$",
     r"The \emph{tri-stratum} $\Tri(P)$ of a multiaffine polynomial $P$ is the set of triples "
     r"$(i,j,k)$ of coordinate directions such that $\partial_i \partial_j \partial_k P = 0$ "
     r"identically.  The \emph{parity rank} measures how many independent parity-signed directions "
     r"appear in the first-jet gradient.",
     [], ["def:polyMA"]),

    (3, "cor:tri_rank",
     "corollary", "Rank-stratum equivalence",
     r"For an irreducible GA polynomial $R$ in the type-$(\alpha)$ regime, the parity rank of the "
     r"first-level derivative is exactly 2.  This forces $R$ to be a Schwarzian BKP level twist "
     r"$\sBKP^\gamma$ up to $\declsim$.",
     [], ["def:tri", "def:fourRegimes"]),

    (3, "def:split_det",
     "definition", "Split determinants and face-ratio escape",
     r"For a type-$(F)$ face factor $F_i$ of $R$, the \emph{split determinant} measures the "
     r"independence of the face polynomial from the complementary coordinates.  "
     r"\emph{Face-ratio escape} occurs when the ratio of two face polynomials is not constant, "
     r"producing the edge-quadric family.",
     [], ["def:polyMA", "def:fourRegimes"]),

    (3, "thm:regular_face",
     "theorem", "Regular first-face stratum",
     r"For an irreducible GA polynomial $R$ with a regular first jet, the face polynomial "
     r"$F_i = R|_{x_i=0}$ factors as a product of two affine linear factors whose ratio is "
     r"a Möbius function of the remaining variables. This forces $R$ into one of the Miwa, "
     r"edge-quadric, affine, or quartic-binomial families.",
     [], ["def:irrRep", "def:fourRegimes", "def:split_det"]),

    (3, "prop:rigid_sbkp",
     "proposition", "Three-product-surface rigidity of sBKP",
     r"The Schwarzian BKP polynomial $\sBKP^0$ is the unique (up to scalar) multiaffine "
     r"polynomial vanishing on every product of three linear functions of the form "
     r"$(x_0 - x_7)(x_1 - x_6)(x_2 - x_5)(x_3 - x_4)$ type surface.  This rigidity forces "
     r"the type-$(\alpha)$ regime into the sBKP family.",
     [], ["def:irrRep", "cor:tri_rank"]),

    # =========================================================================
    # Chapter 4: Phase 1 — Regular Diagonal Roots
    # =========================================================================
    (4, "lem:segre_jet",
     "lemma", "Rank-one gradient at a regular diagonal root",
     r"If $R$ is a multiaffine generically agreeing polynomial with a regular diagonal root "
     r"$(p,p,p,p,p^2,p^2,p^2,p^3)$, then the gradient $\nabla R$ at that root has rank one "
     r"and lies on the Segre cone: $(\partial_i R)(\partial_j R) = (\partial_0 R)(\partial_{ij} R)$ "
     r"for all $i, j$.",
     [("rankOne_grad_of_genericAgree", NS_JET)],
     ["def:polyMA", "def:genericAgree"]),

    (4, "thm:segre_general",
     "theorem", "Linear Segre theorem in every dimension",
     r"Over any commutative ring, a multilinear form whose evaluation on a Segre point "
     r"$(f_1 \otimes \cdots \otimes f_n)$ is nonzero factors as a product of $n$ linear forms.  "
     r"This is the foundational rigidity lemma for the classification: the first jet at a regular "
     r"diagonal root is a Segre vector $(pqr, qr, pr, pq, r, q, p, 1)$.",
     [], ["lem:segre_jet"]),

    (4, "lem:exists_normN",
     "lemma", "Normal form at a regular constant root",
     r"Every multiaffine GA polynomial $R$ with a regular first jet can be translated "
     r"(by a diagonal constant shift) so that its root is at $0$ and its gradient is the "
     r"Segre vector $\mathbf{s}(p,q,r)$ for some $(p,q,r) \in (\mathbb{K}^*)^3$.",
     [("exists_normN_of_regJet", NS_JET)],
     ["lem:segre_jet", "thm:segre_general"]),

    (4, "lem:eq_of_agree",
     "lemma", "Rigidity: two agreeing rules are equal",
     r"If two multiaffine GA polynomials $R, R'$ with root $0$ agree in degrees $\le n_0$ "
     r"and the first-jet operator $D_L$ has zero kernel in all degrees $n_0 < k \le 8$, "
     r"then $R = R'$.",
     [("eq_of_agree", NS_JET)],
     ["lem:exists_normN", "thm:segre_general"]),

    (4, "lem:ker_A",
     "lemma", "Degree-2 kernel for generic jet (Case A)",
     r"For a Segre first jet $(p,q,r)$ not on a sign character and not on the line $p=q=r=-1$, "
     r"the degree-2 kernel of $D_L$ is zero (pivoted).  This covers the generic case of "
     r"Phase 1.",
     [("KerA2", NS_JET), ("KerAHi", NS_JET)],
     ["lem:eq_of_agree"]),

    (4, "lem:ker_B",
     "lemma", "Degree-2 kernel on the line $(-1,q,-1)$ (Case B)",
     r"For a Segre first jet $(-1, q, -1)$ with $q \ne \pm 1$, the degree-2 kernel of $D_L$ "
     r"is again zero (pivoted differently). Together with Case A, this exhausts the generic locus.",
     [("KerB2", NS_JET), ("KerBHi", NS_JET)],
     ["lem:eq_of_agree"]),

    (4, "lem:phase1_signCases",
     "lemma", "Sign-character and cubic-direction case analysis",
     r"The special jets at sign characters $(\pm 1, \pm 1, \pm 1)$ produce cubic direction "
     r"obstructions.  Detailed case analysis (Cases C, D, E of Theorem 5) shows each resolves "
     r"to either an affine linear rule, a Miwa rule, or is immediately excluded by the degree-4 "
     r"kernel argument.",
     [], ["lem:ker_A", "lem:ker_B"]),

    (4, "thm:thm5",
     "theorem", "Phase 1 classification: regular diagonal roots",
     r"Every irreducible full-support multiaffine GA polynomial over an algebraically closed "
     r"field of characteristic zero with a regular first jet lies in $\mathrm{IrrClass}$: it is "
     r"$\declsim$-equivalent to a Miwa rule $M_{1,r}$, an edge-quadric, an affine linear rule, "
     r"or one of the 7 agreeing quartic binomials.",
     [("thm5_input", NS_JET)],
     ["lem:ker_A", "lem:ker_B", "lem:phase1_signCases", "thm:regular_face"]),

    # =========================================================================
    # Chapter 5: Phase 2 — Regular Level Data
    # =========================================================================
    (5, "lem:level_order",
     "lemma", "Level ideal power-3 vanishing",
     r"No nonzero multiaffine polynomial vanishes to order three along the level subspace "
     r"$\mathcal{L}$.  Those vanishing to order two have an explicit block normal form $w_2(F)$.",
     [("eq_zero_of_mem_levelIdeal_pow_three", NS_JET),
      ("exists_w2Poly_of_mem", NS_JET)],
     ["def:fourRegimes"]),

    (5, "lem:pair_kernel",
     "lemma", "Pair-kernel degree-2 bound (PairKer2)",
     r"For a level-regular pair $(R_{\mathrm{lo}}, R_{\mathrm{up}})$ normalized at a "
     r"Segre level point $(p, q)$, the degree-2 pair-kernel of the joint first-jet operator "
     r"is zero (pivoted).  Degrees 3–8 are also zero.",
     [("PairKer2", NS_JET)],
     ["lem:level_order", "lem:eq_of_agree"]),

    (5, "lem:pair_tower",
     "lemma", "Pair tower: consistent two-rule systems",
     r"A consistent two-rule system $(R_{\mathrm{lo}}, R_{\mathrm{up}})$ with both rules "
     r"satisfying $\mathrm{GenericAgree}$ and sharing a level-regular common solution forms a "
     r"\emph{pair tower}: the joint jet hierarchy forces both rules into Möbius images of "
     r"a single member of the irreducible list.",
     [], ["lem:pair_kernel", "thm:segre_general"]),

    (5, "lem:thm12_norm",
     "lemma", "Level normalization",
     r"Every level-regular irreducible GA rule can be normalized (by a Möbius transformation "
     r"on the level variable) so that the level value is $0$ and the pair of "
     r"level-restricted rules has a Segre structure at $(p, q) \in (\mathbb{K}^*)^2$.",
     [], ["def:fourRegimes", "lem:level_order"]),

    (5, "thm:thm12",
     "theorem", "Phase 2 classification: regular level data",
     r"Every irreducible full-support multiaffine GA polynomial over an algebraically closed "
     r"field of characteristic zero with level-regular data lies in $\mathrm{IrrClass}$: it is "
     r"$\declsim$-equivalent to a Miwa rule, an edge-quadric, an affine linear rule, or one "
     r"of the quartic binomials.",
     [("thm12_input", NS_JET)],
     ["lem:pair_kernel", "lem:pair_tower", "lem:thm12_norm"]),

    # =========================================================================
    # Chapter 6: Phase 3 — Schwarzian BKP
    # =========================================================================
    (6, "def:sBKPc",
     "definition", "Schwarzian BKP and level twists",
     r"The \emph{Schwarzian BKP polynomial} $\sBKP^c$ for $c \in \mathbb{K}$ is the 24-term "
     r"degree-4 multiaffine polynomial whose coefficients are integer linear combinations of "
     r"the BKP terms plus $c$-dependent deformation terms.  The \emph{level twist} "
     r"$\sBKP^\gamma := \mathrm{cubePull}(\sBKP^0, \mu_\gamma)$ applies a Möbius matrix "
     r"$\gamma \in \mathrm{GL}_2(\mathbb{K})$ to the first and last variables.",
     [], ["def:irrRep"]),

    (6, "lem:conjS1",
     "lemma", "Order-one vanishing along $\\mathcal{L}$ is impossible",
     r"No irreducible multiaffine GA polynomial can vanish to exactly order one along the "
     r"level subspace $\mathcal{L}$ while remaining in the type-$(\alpha)$ regime.  "
     r"The first-order coefficient (a $W_1$ form) is forced to zero by the GA condition.",
     [("conjS1", NS_CONJ)],
     ["lem:level_order", "cor:tri_rank"]),

    (6, "lem:conjS2",
     "lemma", "Order-two: $W_2$ blowup and sBKP rigidity",
     r"For a type-$(\alpha)$ irreducible GA polynomial $R$ vanishing to order two along "
     r"$\mathcal{L}$, the $W_2$ normal form together with the parity rank-2 constraint "
     r"forces $R$ to be a Möbius level twist of $\sBKP^0$.  The rigidity argument uses the "
     r"three-product-surface characterization of sBKP.",
     [], ["lem:conjS1", "prop:rigid_sbkp", "cor:tri_rank"]),

    (6, "thm:conjS",
     "theorem", "Schwarzian BKP characterization (Conjecture S)",
     r"Over any algebraically closed field of characteristic zero, every irreducible full-support "
     r"multiaffine GA polynomial of type $(\alpha)$ is $\declsim$-equivalent to a Schwarzian BKP "
     r"level twist $\sBKP^\gamma$ for some $\gamma \in \mathrm{GL}_2(\mathbb{K})$ with "
     r"$\det \gamma \ne 0$.",
     [("conjS", NS_CONJ)],
     ["lem:conjS1", "lem:conjS2", "def:sBKPc"]),

    # =========================================================================
    # Chapter 7: Residual Singular Case
    # =========================================================================
    (7, "lem:rds_divisor",
     "lemma", "Formal pivot divisibility",
     r"In the residual (non-regular, non-level-regular, non-type-$(\alpha)$) regime, "
     r"the derivative of $R$ along any direction $\partial_i R$ formally divides into the "
     r"\emph{pivot polynomial} of the D2 node.  This divisibility is the key algebraic "
     r"handle for the residual case.",
     [], ["def:fourRegimes"]),

    (7, "cor:d2_complement",
     "corollary", "Vertex complementation",
     r"In the D2(0,0) residual case, the polynomial $R$ satisfies a vertex-complementation "
     r"symmetry: $R(x_S) = \varepsilon \cdot R(x_{S^c})$ for some sign $\varepsilon$ and "
     r"all subsets $S$.  This immediately constrains the support structure.",
     [], ["lem:rds_divisor"]),

    (7, "thm:hessian_rigid",
     "theorem", "Universal Hessian rigidity",
     r"In every residual D2 sub-case, the Hessian matrix of $R$ evaluated at the singular "
     r"locus is forced to have rank exactly 1.  This \emph{universal Hessian rigidity} "
     r"excludes all candidate normal forms that are not already in $\mathrm{IrrClass}$.",
     [], ["cor:d2_complement", "lem:rds_divisor"]),

    (7, "lem:rds_weighted",
     "lemma", "Finite weighted Taylor obstruction",
     r"The weighted Taylor expansion of a residual D2 candidate around the singular point "
     r"produces a finite system of polynomial obstructions (the \emph{weighted Taylor "
     r"obstruction}).  Solving this system shows the candidate must vanish, excluding all "
     r"residual cases.",
     [], ["thm:hessian_rigid"]),

    (7, "thm:residual",
     "theorem", "Exclusion of the residual regime",
     r"Over any algebraically closed field of characteristic zero, no irreducible full-support "
     r"multiaffine GA polynomial lies in the residual (non-regular, non-level-regular, "
     r"non-type-$(\alpha)$) regime.  The residual regime is empty.",
     [("residual_unconditional", NS_RDS)],
     ["lem:rds_divisor", "cor:d2_complement", "thm:hessian_rigid", "lem:rds_weighted"]),

    # =========================================================================
    # Chapter 8: Solution Theory
    # =========================================================================
    (8, "def:isLatticeSol3D",
     "definition", "Global $\\mathbb{Z}^3$ lattice solution",
     r"A function $u : \mathbb{Z}^3 \to \mathbb{K}$ is a \emph{global lattice solution} of a "
     r"multiaffine cube rule $P$ if $P(u(i,j,k), u(i+1,j,k), \ldots, u(i+1,j+1,k+1)) = 0$ "
     r"for all $(i,j,k) \in \mathbb{Z}^3$.  Similarly for 4D solutions $u : \mathbb{Z}^4 \to \mathbb{K}$.",
     [("IsLatticeSol3D", NS_SOL), ("IsLatticeSol4D", NS_SOL)],
     ["def:polyMA"]),

    (8, "thm:irrRepRegime",
     "theorem", r"Linearizability vs.\ genuine integrability dichotomy",
     r"Every valid $a : \mathrm{IrrRep}(\mathbb{K})$ has a well-defined \emph{solution regime}: "
     r"$a$ is \emph{genuinely integrable} iff it is a Miwa rule $M_{1,r}$ or a Schwarzian BKP "
     r"level twist $\sBKP^\gamma$.  All five remaining families are \emph{linearizable} and "
     r"admit complete explicit $\mathrm{iff}$ general solutions on $\mathbb{Z}^3$.",
     [("irrRepRegime", NS_SOL),
      ("irrRepRegime_eq_genuinelyIntegrable_iff", NS_SOL)],
     ["def:irrRep", "def:isLatticeSol3D"]),

    (8, "thm:sol_lin_complete",
     "theorem", "Complete linearizable solution theory",
     r"For each of the five linearizable irreducible families: "
     r"(1) \textbf{Affine linear}: $u$ solves iff the affine operator $\Delta_{pqr} u = c$ holds "
     r"everywhere (exponential/superposition solutions, $\mathrm{affOp}$). "
     r"(2) \textbf{Edge-quadric} (generic): $u$ solves iff it is Darboux-integrable "
     r"($u = \phi(i,j) \cdot \psi(j,k)$, edge potential). "
     r"(3) \textbf{Edge-quadric} (exceptional): rational linear-fractional solutions. "
     r"(4) \textbf{Quartic binomials}: log-linear monomial solutions $u = \alpha^i \beta^j \gamma^k \cdot (\text{sign})$.",
     [("isLatticeSol3D_u0AffPoly_iff_affOp", NS_SOL),
      ("isLatticeSol3D_u0EdgeQuad_iff_darboux", NS_SOL)],
     ["def:isLatticeSol3D", "def:irrRep", "thm:irrRepRegime"]),

    (8, "thm:sol_int_complete",
     "theorem", "Solution theory of Miwa/BKP and Schwarzian BKP",
     r"\textbf{Miwa/BKP}: $u : \mathbb{Z}^3 \to \mathbb{K}$ solves $M_{1,r}$ iff it is "
     r"gauge-equivalent to a Miwa gauge $u(i,j,k) = c \cdot a_1^i a_2^j a_3^k$ modulo "
     r"one-soliton and Pfaffian tau-function solutions.  "
     r"\textbf{Schwarzian BKP}: $u$ solves $\sBKP^\gamma$ iff the Möbius-transformed "
     r"quotient $\chi_\gamma(u)$ is a constant-cross-ratio solution of $\sBKP^0$; "
     r"explicit 4D auto-Bäcklund lifts are available.",
     [("isLatticeSol3D_u0MiwaPoly_exp", NS_SOL),
      ("isLatticeSol3D_sBKP0_mobius_iff", NS_SOL)],
     ["def:isLatticeSol3D", "def:irrRep", "thm:irrRepRegime"]),

    (8, "thm:irrRep_sol3D",
     "theorem", "Every valid IrrRep has an explicit 3D lattice solution",
     r"Over any algebraically closed field of characteristic zero, every valid "
     r"$a : \mathrm{IrrRep}(\mathbb{K})$ admits at least one explicitly constructible global "
     r"$\mathbb{Z}^3$ lattice solution (a nowhere-vanishing solution for the binomial families).",
     [("o2_irrRep_exists_sol3D", NS_SOL),
      ("exists_nonvanishing_sol3D_of_agreeingBinom", NS_SOL)],
     ["def:isLatticeSol3D", "def:irrRep", "thm:irrRepRegime"]),

    (8, "thm:pt_merge",
     "theorem", "Merges and sharp separation under $\\sim_{\\mathrm{pt}}$",
     r"The point-transformation quotient $\ptsim$ collapses: "
     r"(i) all Schwarzian BKP level twists $\sBKP^\gamma$ ($\gamma \in \mathrm{GL}_2$) to one class; "
     r"(ii) the homogeneous and essential affine families to one class; "
     r"(iii) the generic and exceptional edge-quadrics to one class.  "
     r"All remaining moduli (Miwa parameter $r$, quartic binomial index $i$, binomial ratio $\kappa$) "
     r"are sharp invariants.",
     [("o2_pt_irr_coverage", "IntegrableSystems.CubeType."),
      ("o2_pt_irr_separation", "IntegrableSystems.CubeType.")],
     ["def:irrRep", "def:pt", "thm:sol_summary"]),
]

# ---------------------------------------------------------------------------
# Build ID and lean lookup tables
# ---------------------------------------------------------------------------

LABEL_TO_IDX = {s[1]: i for i, s in enumerate(STMTS)}
LABEL_TO_ID  = {s[1]: mk_id(s[1]) for s in STMTS}
CHAPTER_NAMES = CHAPTERS_META

def make_lean_list_full(lean_pairs):
    """Full lean entries for data.json."""
    out = []
    for short, ns in lean_pairs:
        name = f"{ns}{short}"
        f = LEAN_FILES.get(short, "")
        out.append({"name": name, "status": "lean_ok", "file": f, "code": ""})
    return out

def make_lean_list_names(lean_pairs):
    """Just names for chapter stmt blocks."""
    return [f"{ns}{short}" for short, ns in lean_pairs]

def lean_status(lean_pairs):
    return "lean_ok" if lean_pairs else "lean_missing"

# ---------------------------------------------------------------------------
# Build entries
# ---------------------------------------------------------------------------

def build_entry(s, full=True):
    ch_idx, label, kind, title, body, lean_pairs, deps = s
    chapter_name = CHAPTERS_META[ch_idx]
    eid = LABEL_TO_ID[label]
    lean = make_lean_list_full(lean_pairs) if full else make_lean_list_names(lean_pairs)
    return {
        "id": eid,
        "label": label,
        "title": title,
        "chapter": chapter_name,
        "kind": kind,
        "level": None,
        "ref": None,
        "sketch": False,
        "body": body,
        "lean_status": lean_status(lean_pairs),
        "mathlib_name": None,
        "status": None,
        "tags": None,
        "lean": lean,
        "deps": deps,
        "reviewed": False,
        "maths_verdict": None,
        "lean_verdict": None,
        "reviews": [],
        "comments": [],
    }

# ---------------------------------------------------------------------------
# Build chapters structure
# ---------------------------------------------------------------------------

def build_chapters_data():
    """Chapters as blocks list (for data.json chapters key)."""
    chapters = []
    # Group stmts by chapter
    from collections import defaultdict
    by_ch = defaultdict(list)
    for s in STMTS:
        by_ch[s[0]].append(s)

    chapter_prose = {
        0: r"This blueprint covers the complete, unconditional, symmetry-free classification of "
           r"multiaffine 3D cube equations consistent around the four-cube, formalized in Lean~4 "
           r"with Mathlib and zero \texttt{sorry}.",
        1: r"We set up the cube and consistency notions, define the exact polynomial criterion for "
           r"generic four-cube agreement, and introduce the declared equivalence~$\declsim$.",
        2: r"Before the irreducible classification, we handle the reducible and partial-support "
           r"cases.  The key step is replacing generic agreement with an explicit guarded normal form.",
        3: r"We describe the five irreducible normal-form families and the rank geometry that "
           r"partitions the irreducible locus into four classification regimes.",
        4: r"Phase~1 handles rules with a regular first jet at a diagonal constant root.  "
           r"The Segre theorem and jet rigidity reduce the classification to kernel computations.",
        5: r"Phase~2 handles rules with a level-regular solution.  The pair tower and "
           r"pair-kernel computations parallel Phase~1 but for two-rule systems.",
        6: r"Phase~3 handles rules whose restriction to the level subspace vanishes to order~$\ge 2$.  "
           r"The parity rank-2 constraint forces every such rule into the sBKP family.",
        7: r"The residual regime consists of rules that are neither regular, level-regular, nor "
           r"type-$(\alpha)$.  We show by Hessian rigidity and weighted Taylor obstructions that "
           r"this regime is empty.",
        8: r"The solution theory establishes the linearizability dichotomy and provides explicit "
           r"global $\mathbb{Z}^3$ lattice solutions for every classified family.",
    }

    for ch_idx, ch_name in enumerate(CHAPTERS_META):
        blocks = []
        prose = chapter_prose.get(ch_idx, "")
        if prose:
            blocks.append({"t": "prose", "tex": prose})
        for s in by_ch[ch_idx]:
            _, label, kind, title, body, lean_pairs, deps = s
            eid = LABEL_TO_ID[label]
            blocks.append({
                "t": "stmt",
                "label": label,
                "labels": [label],
                "title": title,
                "content_type": kind,
                "lean": make_lean_list_names(lean_pairs),
                "uses": deps,
                "leanok": bool(lean_pairs),
                "mathlibok": False,
                "sketch": False,
                "level": None,
                "ref": None,
                "body": body,
            })
        # Count stmts in chapter to give numbering hint
        labels = {s[1]: LABEL_TO_ID[s[1]] for s in by_ch[ch_idx]}
        chapters.append({
            "title": ch_name,
            "blocks": blocks,
            "labels": labels,
            "num": ch_idx,
        })
    return chapters

# ---------------------------------------------------------------------------
# Build the DOT graph and SVG
# ---------------------------------------------------------------------------

def build_dot(entries):
    lines = ["digraph G {",
             "  rankdir=TB;",
             "  node [shape=box, fontsize=9, margin=\"0.1,0.05\"];",
             "  edge [arrowsize=0.6];"]
    for e in entries:
        label = e["label"]
        eid = e["id"]
        kind = e["kind"]
        short_title = e["title"][:40].replace('"', "'")
        # Color nodes by kind
        colors = {
            "theorem": "#c8e6c9",
            "definition": "#bbdefb",
            "lemma": "#fff9c4",
            "proposition": "#ffe0b2",
            "corollary": "#f8bbd0",
        }
        color = colors.get(kind, "#f5f5f5")
        lines.append(f'  "{eid}" [label="{short_title}", style=filled, fillcolor="{color}"];')
    for e in entries:
        eid = e["id"]
        for dep in e.get("deps", []):
            dep_id = LABEL_TO_ID.get(dep)
            if dep_id:
                lines.append(f'  "{dep_id}" -> "{eid}";')
    lines.append("}")
    return "\n".join(lines)

def run_dot(dot_src: str) -> str:
    try:
        result = subprocess.run(
            ["/usr/bin/dot", "-Tsvg"],
            input=dot_src.encode(),
            capture_output=True,
            timeout=30,
        )
        if result.returncode == 0:
            return result.stdout.decode()
        else:
            print("dot stderr:", result.stderr.decode()[:200], file=sys.stderr)
    except Exception as exc:
        print(f"dot failed: {exc}", file=sys.stderr)
    # Fallback: empty SVG
    return '<svg xmlns="http://www.w3.org/2000/svg" width="100" height="100"><text y="20">Graph unavailable</text></svg>'

# ---------------------------------------------------------------------------
# Main generation
# ---------------------------------------------------------------------------

def main():
    BP.mkdir(parents=True, exist_ok=True)
    PRJ.mkdir(parents=True, exist_ok=True)
    (PRJ / "chapters").mkdir(parents=True, exist_ok=True)

    # Build entry lists
    full_entries  = [build_entry(s, full=True)  for s in STMTS]
    graph_entries = [build_entry(s, full=True)  for s in STMTS]  # same schema

    # Build DOT SVG
    dot_src = build_dot(full_entries)
    svg = run_dot(dot_src)
    gvsvg = {"overview": svg}

    # Build chapters
    chapters_data = build_chapters_data()

    # Build refs (labels for sections)
    refs = {
        f"sec:ch{i}": {"num": str(i+1), "id": None, "abbr": "Chapter", "kind": "chap",
                       "ch": i, "anchor": ""}
        for i in range(len(CHAPTERS_META))
    }

    # loc: label -> chapter index
    loc = {e["id"]: e["chapter"] for e in full_entries}

    # Stats
    n_total = len(STMTS)
    n_done  = sum(1 for s in STMTS if s[5])  # has lean
    n_todo  = n_total - n_done

    # -------------------------------------------------------------------
    # project.json / data.json (same content)
    # -------------------------------------------------------------------
    proj_data = {
        "title": "C4 Classification",
        "mode": "doc",
        "chapters": chapters_data,
        "entries": full_entries,
        "refs": refs,
        "loc": loc,
        "bib": [
            {"key": "ABS2003", "type": "article",
             "title": "Classification of integrable equations on quad-graphs",
             "author": "Adler, V. E. and Bobenko, A. I. and Suris, Yu. B.",
             "year": "2003", "journal": "Commun. Math. Phys.", "volume": "233",
             "pages": "513--543"},
            {"key": "Boll2011", "type": "article",
             "title": "Classification of 3D consistent quad-equations",
             "author": "Boll, Raphael",
             "year": "2011", "journal": "J. Nonlinear Math. Phys.", "volume": "18",
             "pages": "337--365"},
            {"key": "Miwa1982", "type": "article",
             "title": "On Hirota's difference equations",
             "author": "Miwa, Tetsuji",
             "year": "1982", "journal": "Proc. Japan Acad. Ser. A", "volume": "58",
             "pages": "9--12"},
        ],
        "docTitle": "Multiaffine cube equations consistent around the four-cube",
        "docAuthor": "Kristoffer Josefsson",
        "macros": MACROS,
        "repo": "https://github.com/kejace/c4-classification",
        "theme": THEME,
        "customTabs": [],
        "gvsvg": gvsvg,
        "extrefs": {},
    }

    # -------------------------------------------------------------------
    # graph.json
    # -------------------------------------------------------------------
    graph_data = {
        "entries": graph_entries,
        "gvsvg": gvsvg,
    }

    # -------------------------------------------------------------------
    # coverage.json
    # -------------------------------------------------------------------
    coverage = {
        "kind": "c4",
        "roots": {
            "IntegrableSystems.CubeType.O2MainProof.o2_irrClass_unconditional": [
                e["id"] for e in full_entries if e["lean_status"] == "lean_ok"
            ],
        },
    }

    # -------------------------------------------------------------------
    # Write all files
    # -------------------------------------------------------------------
    def write_json(path, data, indent=None):
        path.write_text(json.dumps(data, ensure_ascii=False, indent=indent), encoding="utf-8")
        print(f"  wrote {path.relative_to(ROOT)}")

    write_json(PRJ / "project.json",  proj_data)
    write_json(PRJ / "data.json",     proj_data)
    write_json(PRJ / "graph.json",    graph_data)
    write_json(PRJ / "extrefs.json",  {})
    write_json(PRJ / "coverage.json", coverage)
    write_json(PRJ / "proof-provenance.json", [])
    write_json(PRJ / "current-proof-provenance.json", {})
    write_json(PRJ / "proof-source-resolutions.json", {})

    # Write chapter files
    for i, ch in enumerate(chapters_data):
        write_json(PRJ / "chapters" / f"{i}.json", ch)

    # -------------------------------------------------------------------
    # figures.json
    # -------------------------------------------------------------------
    write_json(BP / "figures.json", {})

    # -------------------------------------------------------------------
    # index.html
    # -------------------------------------------------------------------
    hgraph_data = {
        "title": "C4 Classification · Blueprint",
        "subtitle": "Multiaffine cube equations consistent around the four-cube",
        "brand": None,
        "overviewHtml": None,
        "tabs": [],
        "footer": None,
        "sections": [{
            "category": None,
            "subtitle": None,
            "theme": THEME,
            "projects": [{
                "name": "C4 Classification",
                "root": "c4",
                "category": None,
                "author": "Kristoffer Josefsson",
                "bookTitle": "Multiaffine cube equations consistent around the four-cube",
                "tag": None,
                "links": None,
                "icon": None,
                "image": None,
                "imageAlt": None,
                "imageOffset": None,
                "imageFit": "contain",
                "blurb": None,
                "theme": THEME,
                "stats": {
                    "statements": n_total,
                    "done": n_done,
                    "partial": 0,
                    "todo": n_todo,
                    "pct": round(100 * n_done / max(n_total, 1)),
                },
            }],
        }],
    }

    # Read the cd4vt index.html to get the asset references
    cd4vt_idx = Path("/home/kejace/devel/cd4vt/site/blueprint/index.html").read_text()
    # Extract the asset script/link lines
    import re
    asset_lines = re.findall(
        r'<script type="module"[^>]+src="./assets/[^"]*"[^>]*></script>|'
        r'<link rel="stylesheet"[^>]+href="./assets/[^"]*"[^>]*>',
        cd4vt_idx
    )
    assets_html = "\n    ".join(asset_lines)

    extra_html = (
        '<link rel="stylesheet" href="./reader.css">'
        '<script type="module" src="./reader-bridge.js"></script>'
        '<link rel="stylesheet" href="./reader-current.css">'
        '<link rel="stylesheet" href="./oldschool.css">'
        '<script type="module" src="./reader-current.js"></script>'
    )

    index_html = textwrap.dedent(f"""\
        <!doctype html>
        <html lang="en">
          <head>
            <meta charset="UTF-8" />
            <meta name="viewport" content="width=device-width, initial-scale=1.0" />
            <title>C4 Classification · Blueprint</title>
            <script>window.__HGRAPH_DATA__={json.dumps(hgraph_data, ensure_ascii=False, separators=(',', ':'))}</script>
            <!-- __HGRAPH_DATA__: a static export (hgraph site) injects
                 <script>window.__HGRAPH_DATA__={{...}}</script> here; `hgraph serve`
                 leaves it empty and the app fetches /api/site instead. -->
            {assets_html}
          {extra_html}</head>
          <body><header class="blueprint-site-nav"><a class="blueprint-site-brand" href="/web/"><span aria-hidden="true">◇</span> Multiaffine cube equations consistent around the four-cube</a><nav aria-label="Main"><a href="/web/">Home</a><a href="/web/blueprint/#/c4" aria-current="page">Blueprint</a><a href="/paper/o2-cube-classification.pdf">Paper</a><a href="https://github.com/kejace/c4-classification">GitHub</a></nav></header>
            <div id="root"></div>
          </body>
        </html>
        """)

    (BP / "index.html").write_text(index_html, encoding="utf-8")
    print(f"  wrote site/blueprint/index.html")

    # -------------------------------------------------------------------
    # Verify all Lean names referenced actually exist in the repo
    # -------------------------------------------------------------------
    print("\nVerifying Lean declaration names...")
    missing = []
    for s in STMTS:
        for short, ns in s[5]:
            full_name = f"{ns}{short}"
            # Check in Challenge.lean and IntegrableSystems/
            found = False
            for search_path in [
                ROOT / "Challenge.lean",
                ROOT / "IntegrableSystems",
            ]:
                # Use the last dotted component for source matching (e.g. "Initial.EightSlopeRegular" → "EightSlopeRegular")
                search_name = short.split(".")[-1]
                if search_path.is_dir():
                    for lean_f in search_path.rglob("*.lean"):
                        txt = lean_f.read_text(errors="ignore")
                        if f" {search_name}" in txt or f"\n{search_name}" in txt:
                            found = True
                            break
                elif search_path.is_file():
                    txt = search_path.read_text(errors="ignore")
                    if f" {search_name}" in txt or f"\n{search_name}" in txt:
                        found = True
                if found:
                    break
            if not found:
                missing.append((full_name, s[1]))

    if missing:
        print(f"  WARNING: {len(missing)} Lean name(s) not found in source:")
        for name, label in missing[:10]:
            print(f"    {name}  (in {label})")
    else:
        print(f"  All {sum(len(s[5]) for s in STMTS)} Lean names verified OK.")

    print(f"\nBlueprint generated: {n_total} statements, {n_done} with Lean, {n_todo} without.")

if __name__ == "__main__":
    main()
