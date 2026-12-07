The code in this repo is for Shimura curves with level structure. It can be used to compute invariants such as the genus, write the invariants to a formatted string and read data directly into MAGMA from text files if stored for those paramaters.

Fix $(O,\pm \mu,N)$ where $O$ is (a maximal) order in an indefinite rational quaternion algebra $B$, $\mu$ is a polarized element and $N$ is an integer. 

In analogy with the $H < \mathrm{GL}_2(\mathbb{Z}/N\mathbb{Z})$ for modular curves, there is an $H$ which depends on on the triple above and has an associated Shimura curve $X_H$. This requires some more explanation: 
- Let $\mathrm{Aut}_{\pm \mu}(O)$ be the automorphisms of $O$ which preserve $\pm \mu$.
- $(O/N)^\times$ is just the units of the ring $O/N$.
- $G = \mathrm{Aut}_{\pm \mu}(O) \ltimes (O/N)^\times$, with the semidirect product naturally defined.

$G$ plays the role of $\mathrm{GL}_2(\mathbb{Z}/N\mathbb{Z})$, $(O/N)^\times$ is where the Galois representation lives if the surface has QM defined already and $\mathrm{Aut}_{\pm \mu}(O)$ is like refined Atkin-Lehner involutions. A **PQM surface** has its Galois representatin contained in $G$, this is called the enhanced representation, see section 3.5 of https://arxiv.org/abs/2308.15193 for more details.

Make sure you are working one directory above this repository. To load the intrinsics do
```
AttachSpec("ShimCurve/spec");
```

# Tests

Run the tests from the root of this repository:
```
magma -b tests/run_quick.m < /dev/null
magma -b tests/run_all.m < /dev/null
```
Each runner prints a `[PASS]`, `[FAIL]` or `[SKIP]` line per check and ends with the
number of passes, failures and skips. Each test file runs in its own Magma process,
started with the command in the environment variable `MAGMA_CMD` (which the `magma`
launcher sets if it is not already set) or else with the `magma` on the `PATH`. A
failed check stops only its file. The runner also counts one failure for a file that
does not exist, for a file whose output has a Magma error line (`User error`, `Runtime
error`, ...) other than a failed check's, since Magma skips some erroneous statements
and carries on, and for a file that does not finish. An error that a test catches and
then prints also counts as a failure. It exits with status 1 if anything failed and 0
otherwise. The `[SKIP]` line printed by `tests/selftest_helpers.m` checks the skip
counter and is not counted. Started from another directory, a runner stops with
status 1. A test that hangs blocks the run, since there is no timeout, and a test that
redirects its output with `SetOutputFile` can hide an error from the runner.

`tests/run_all.m` also runs the tests of the PQM-surface code (`code/pqm-surfaces`),
which need [CHIMP](https://github.com/edgarcosta/CHIMP), Edgar Costa's collection of
Magma packages (it supplies `HeuristicEndomorphismAlgebra`, `ComplexFieldExtra` and
others), and PARI/GP's `gp`, version 2.9 or later, on the `PATH`. Clone CHIMP with its
submodules next to this repository, so that its spec file is `../CHIMP/CHIMP.spec`:
```
git clone --recurse-submodules https://github.com/edgarcosta/CHIMP.git ../CHIMP
```
or set the environment variable `CHIMP_SPEC` to the path of `CHIMP.spec` elsewhere.
Without CHIMP, or with a checkout whose submodules are missing, those tests are
reported as skipped, not passed. They were last run against CHIMP commit `8c59368`.

# Data for LMFDB

The tables in ```data/genera-tables``` form the table ```gps_shimura_test``` (```data/genera-tables/make-table.m``` describes the columns ```base_genus``` and ```ram_data_elts```). There is one file ```genera-D<order>-deg<deg>-k<k>-N<N>.m``` per order, degree $\deg \mu$, class $k$ and level $N \in \{1, 2, 3, 4, 6\}$, where ```<order>``` is the order label: discB for a maximal order (```genera-D6-deg1-k1-N3.m```) and discB.discO for an Eichler order (```genera-D6.30-deg1-k1-N3.m```), and $k$ is the class of $(O, \pm\mu)$ in ```PolarizedOrderClasses```, the last component of ```mu_label```. The shipped files cover, at every degree with a polarized element:
- every maximal order with $D < 100$: 400 files, 74304 rows (2198 of them for $D = 6$);
- the Eichler orders 6.30, 6.42, 10.30, 14.42, 15.30, 21.42 and 22.66: 140 files, 22373 rows.

Each file is for the $\mu$ that ```HasPolarizedElementOfDegree``` returns, which is in class $k = 1$ for every shipped file; where a degree has several classes, the others ($k \ge 2$) are not tabulated yet.

The labels of the subgroups (and with them generators, Glabel, psl2label, ram_data_elts, fuchsian_index, nu2, autmuO_norms, is_split and scalar_label) depend on Magma's random state, so the files were written with the seed fixed, one Magma session per file, from the root of the repository:
```
magma -S 1 D:=<order> deg:=<deg> k:=1 N:=<N> data/genera-tables/generate.m < /dev/null
```
for instance
```
for deg in 1 2 6; do for N in 1 2 3 4 6; do
  magma -S 1 D:=6 deg:=$deg k:=1 N:=$N data/genera-tables/generate.m < /dev/null
done; done
```
for $D = 6$. A session that writes several files gives other, equally valid rows, even with ```SetSeed(1)``` before each. With Magma V2.30-1, two runs gave byte-identical $D = 6$ files. The whole set took 7.8 CPU hours (2.1 hours on four processes); the longest file is ```genera-D94-deg94-k1-N6.m```, at 756 s, and the $D = 6$ files take 647 s in all.

We also ran
```
EnumerateO(1000 : Write:=true);
EnumerateOmu(1000 : write:=true);
```
(and ```EnumerateOmuTxt(1000 : write:=true)``` for the two ```.txt``` files; rows are the isomorphism classes of polarized orders of each degree, for maximal orders and Eichler orders of squarefree level, built from the stored bases in ```quaternion-orders.txt```) to generate the tables in ```data/quaternion-orders```, which in turn form the tables ```quaternion_orders``` and ```quaternion_orders_polarized```.

The tables ```data/genera-tables/SignatureTableX0DN_400_400.txt``` (maximal and Eichler orders, DN <= 400) and ```SignatureTableX0DN_1000_1.txt``` (maximal orders, D < 1000) have one row per class of polarized orders of degree 1, read from the polarized ```.txt``` files above. Their column ```base_genus``` is the genus $h$ of $\Gamma_\mu\backslash\mathcal{H}$, as in the genera tables; ```X0DNBaseGenus``` computes it by Riemann-Hurwitz from Ogg's fixed point counts of the $w_m$, $m \in$ ```AutMuALSubgroup(O, mu)```, since the fundamental domain behind ```NormalizerPlusData``` takes minutes per order already at D = 142. They were written from the root of the repository by
```
X0DNdata(400, 400);
X0DNdata(1000, 1);
```
(about 114 s together, 38 s and 76 s, measured on one Apple Silicon Mac). ```X0DNdata``` writes N = 1..NBound (N = 1 is the maximal order), so NBound = 1 gives exactly the maximal orders. It refuses to resume a file with another header or with old mu_labels: move such a file aside first. It reads the Jacquet-Langlands decomposition of the Jacobian from ```code/jacobian_decomp/cmfdata.txt```, which is not in the repository. Build it with
```
pip install psycopg2-binary
python3 code/jacobian_decomp/make_cmfdata.py
```
which reads the weight 2 newforms of trivial character and level up to 1000 from the LMFDB's public database mirror (about 15 s, 5951 lines). Its rank field is the analytic rank of the Galois orbit, LMFDB's analytic_rank times dim, so the rank column is the analytic rank of the Jacobian. LMFDB's analytic_rank is not proved for every newform (its column analytic_rank_proved); the script reports how many lines have it false, and for the 5951 lines in range (level <= 1000) it is 0. ```CMFLoad``` refuses the whole file if any line, at any level, has a rank that is not a multiple of its dim.

# Types

Since it is not straightforward to work with $G$ directly in MAGMA, new 'types' have been created to support it. These are:
```
- AlgQuatProj :: B^x/Q^x, the quaternion algebra modulo scalars :: QuaternionAlgebraModuloScalars(B::AlgQuat)
- AlgQuatProjElt :: an element of AlgQuatProj :: ElementModuloScalars(BxmodFx::AlgQuatProj, x::AlgQuatElt)
- AlgOrdRes :: O/N :: quo(O::AlgQuatOrd, N::RngIntElt)
- AlgOrdResElt :: an element of AlgOrdRes :: OmodNElement(OmodN::AlgQuatOrdRes, x::AlgQuatOrdElt)
- AlgQuatEnh :: the semidirect product G, allows for N=0 :: EnhancedSemidirectProduct(O::AlgQuatOrd: N:=0)
- AlgQuatEnhElt :: an element of G :: EnhancedElement(Ocirc::AlgQuatEnh, tup::<>)
```

## Example
```
B<i,j>:=QuaternionAlgebra<RationalField() | 3, -1>;
O:=MaximalOrder(B);
BxmodQx:=QuaternionAlgebraModuloScalars(B);
OmodN:=quo(O,3);
w:=BxmodQx!(-3*j+3*i*j);
w^2;
18
w^2 eq BxmodQx!1;
true 18
Genh:=EnhancedSemidirectProduct(O: N:=3);
x:=OmodN!2;
Genh!<w,x>
;
<-3*j + 3*k, [2 0 0 0]>
Genh!<1,1> eq (Genh!<w,x>)^2;
true
```

## Main Intrinsics

```
intrinsic HasPolarizedElementOfDegree(O::AlgQuatOrd,d::RngIntElt : SearchBound := 0) -> BoolElt, AlgQuatElt
  {return an element mu of O such that mu^2 + d*disc(O) = 0 if it exists.}

intrinsic PolarizedOrderClasses(O::AlgQuatOrd, deg::RngIntElt : SearchBound := 0, CountExcess := 0) -> SeqEnum[Rec]
  {the isomorphism classes of polarized orders (O, +-mu) of degree deg, for O maximal or Eichler of
   squarefree level; the class k has the label discB.discO.deg.k (6.6.2.1, 6.30.1.1)}

intrinsic IsTwisting(O::AlgQuatOrd,mu::AlgQuatElt) -> BoolElt
  {(O,mu) is twisting (of degree del = -mu^2/disc(O)) if there exists chi in O and N_Bx(O)
   such that chi^2 = m, m|Disc(O) and mu*chi = -chi*mu. Return true or false; if true 
   return [mu, chi] up to scaling}
   
intrinsic Aut(O::AlgQuatOrd,mu::AlgQuatElt) -> Any
  {Return Aut_{\pm mu}(O). It will be a map from D_n to B^x/Q^x where the codomain 
  is Aut_{\pm mu}(O)}

intrinsic NormalizingElementToGL4(w::AlgQuatElt,O::AlgQuatOrd) -> GrpMatElt 
intrinsic NormalizingElementToGL4modN(w::AlgQuatElt,O::AlgQuatOrd, N::RngIntElt) -> GrpMatElt 
  {O is an order over R. For an element g \in N_Bx(O) the map phi_g : b |--> g^-1bg
  is R-linear hence [g] is an element of M_4(R) after fixing a basis
  this function computes [g] and also returns the R-basis of O.}

intrinsic UnitGroupToGL4(x::AlgQuatOrdElt) -> GrpMatElt 
intrinsic UnitGroupToGL4modN(x::AlgQuatOrdElt,N::RngIntElt) -> GrpMatElt 
  {O is an order over R, this returns a matrix [lambda_g] wrt to a basis
  which is the right regular representation
  lambda_x : y --> y*x where g \in GL_1(O)}

intrinsic EnhancedSemidirectInGL4(Ocirc::AlgQuatEnh) -> Map 
  {create the map from the semidirect product to GL4(R). R depends on the base 
  ring of Ocirc.}

intrinsic EnhancedElementInGL4(g::AlgQuatEnhElt) -> GrpMatElt
  {the enhanced element in GL4(R), R depends on the base ring of g}

intrinsic EnhancedElementRecord(elt::AlgQuatEnhElt) -> Any
  {given <w,x> in Autmu(O) \rtimes (O/N)^x or Autmu(O) \rtimes O^x  return <w,x> as a 
  record along with its embedding in GL_4xGL_4 and just GL_4}

intrinsic EnhancedImageGL4(AutmuO::Map, OmodN::AlgQuatOrdRes) -> GrpMat
  {return the image of the enhanced semidirect product group G in GL4(Z/NZ). The second return value 

intrinsic NormalizerPlusData(O::AlgQuatOrd, mu::AlgQuatElt) -> SeqEnum, SeqEnum, SeqEnum, RngIntElt
  {For Gamma_mu = O^1 <w_d : d in W'> modulo Q^x, W' = AutMuALSubgroup(O, mu):
  standard generators a_1, b_1, ..., a_h, b_h, e_1, ..., e_r with
  [a_1,b_1] ... [a_h,b_h] e_1 ... e_r scalar, the e_j (one per conjugacy class),
  their orders, and the genus h of Gamma_mu\H}

intrinsic NormalizerPlusGenerators(O::AlgQuatOrd, mu::AlgQuatElt) -> SeqEnum
  {the standard generators of Gamma_mu, the positive norm part of the image of Aut(O,mu) O^x}

intrinsic SemidirectToNormalizerKernel(O::AlgQuatOrd,mu::AlgQuatOrdElt) -> SeqEnum 
  {return the kernel of the map form the enhanced semidirect product to N_B^x(O). 
  It is necessarily cyclic and the second value is the generator of the group}

intrinsic NormalizerPlusGeneratorsEnhanced(O::AlgQuatOrd,mu::AlgQuatOrdElt) -> Tup 
  {return generators of the positive norm elements which normalize O in the enhanced semidirect product}

intrinsic EnhancedRamificationData(H::GrpMat, G::GrpMat,O::AlgQuatOrd,mu::AlgQuatElt) -> Any
  {return the image of the standard generators under the monodromy map: a tuple
  [alpha_1, beta_1, ..., alpha_h, beta_h, sigma_1, ..., sigma_r] with
  prod [alpha_i,beta_i] prod sigma_j = 1}

intrinsic EnhancedGenus(sigma::SeqEnum : BaseGenus := 0) -> RngIntElt
  {Genus g of the cover f: X -> Y of degree d with monodromy sigma = [alpha_1,
   beta_1, ..., alpha_h, beta_h, sigma_1, ..., sigma_r], Y = Gamma\H of genus
   BaseGenus = h. Riemann-Hurwitz: 2g - 2 = d(2h - 2) + sum_j (d - #cycles(sigma_j)).}

intrinsic EnumerateH(O::AlgQuatOrd,mu::AlgQuatOrdElt,N::RngIntElt : minimal:=false,PQMtorsion:=false,verbose:=true, lowgenus:=false, write:=false) -> Any
  {return all of the enhanced subgroups in a list with each one being a record}
```

## Example

```
B<i,j,k>:=QuaternionAlgebra< Rationals() | 3,-1 >;
O:=QuaternionOrder([ 1, 1/2 + 1/2*i + 1/2*j + 1/2*k, 1/2 - 1/2*i + 1/2*j - 1/2*k, 1/2 - 1/2*i - 1/2*j + 1/2*k\
 ]);
N:=4;
Ocirc:=EnhancedSemidirectProduct(O : N:=4);
 
tr,mu:=HasPolarizedElementOfDegree(O,1);
mu;
3*j - k
assert mu^2 eq -6;
IsTwisting(O,mu);
true [ 3*j - k, j - k ]
AutmuO:=Aut(O,mu);
AutmuO;
Mapping from: GrpPC to Quotient by scalars of Quaternion Algebra with base ring Rational Field, defined by i^2 = 3, j^2 = -1
    <Id($), 1>
    <w_mu, 3*j - k>
    <w_chi, j - k>
    <w_chi * w_mu, i>
 
 
Hgens:=[ Ocirc!< 1, [ 1, 0, 2, 0 ] >, Ocirc!< 1, [ 3, 1, 0, 1 ] >, Ocirc!< 1, [ 1, 2, 2, 0 ] >, Ocirc!< 1, [ \
3, 0, 3, 3 ] >, Ocirc!< 1, [ 3, 2, 3, 1 ] >, Ocirc!< 1, [ 3, 0, 0, 0 ] >, Ocirc!< -3*j + k, [ 2, 0, 1, 0 ] > ];
HgensGL4:=[ EnhancedElementInGL4modN(g,N) : g in Hgens ];
HGL4:=sub< GL(4,ResidueClassRing(N)) | HgensGL4 >;
 
EnhancedElementRecord(Hgens[2]);
rec<recformat<n: IntegerRing(), enhanced, GL4xGL4, GL4> | 
enhanced := <1, [3 1 0 1]>,
GL4xGL4 := <
[1 0 0 0]
[0 1 0 0]
[0 0 1 0]
[0 0 0 1],

[3 1 0 1]
[0 2 1 0]
[0 3 2 0]
[2 3 3 1]
>,
GL4 := [3 1 0 1]
[0 2 1 0]
[0 3 2 0]
[2 3 3 1]>
 
FixedSubspace(HGL4);
Abelian Group isomorphic to Z/2
Defined on 1 generator in supergroup:
$.1 = 2*$.2 + 2*$.4
Relations:
2*$.1 = 0

G:=EnhancedImageGL4(AutmuO,O,N);
elliptic:=EnhancedEllipticElements(O,mu);
elliptic; 
[
    <3*j - k, [1 0 0 0]>,
    <j - k, [0 0 1 0]>,
    <i, [ 1  0  0 -1]>
]
 
mon:=EnhancedRamificationData(HGL4,G,O,mu);
mon;
[
(1, 2)(3, 4),
(1, 3)(2, 5)(4, 6),
(1, 4, 6, 3, 2, 5)
]
EnhancedGenus(mon);
0
```

## Data

The list of $H$ for each triple $(O,\pm \mu, N)$ is stored in ```data/genera-tables```, one file per order, degree, class and level, ```genera-D<order>-deg<deg>-k<k>-N<N>.m```. The first row of a file names the columns of ```gps_shimura_test```, the second gives their types, and each further row, its fields separated by ```?```, is one $H$. ```data/genera-tables/make-table.m``` describes ```base_genus``` and ```ram_data_elts```: ```ram_data_elts``` is the monodromy $[\alpha_1, \beta_1, \dots, \alpha_h, \beta_h, \sigma_1, \dots, \sigma_r]$ of $X_H \to \Gamma_\mu\backslash\mathcal{H}$ at the standard generators of $\Gamma_\mu$, with $h$ = ```base_genus``` and $\prod [\alpha_i, \beta_i] \prod \sigma_j = 1$, each permutation written as its rank in the Lehmer code.

To load a table, from the root of the repository:
```
list := GeneraTableToRecords(6,1,3);
list[22];
rec<recformat<label, Glabel, order_label, mu_label, coarse_label, psl2label, 
scalar_label, galEnd, discB, discO, deg_mu, level, genus, base_genus, index, 
fuchsian_index, nu2, nu3, nu4, nu6, torsion, autmuO_norms, is_split, generators,
ram_data_elts, raw> | 
    label := 6.6.1.1.3.18.1.b.1,
    Glabel := 16.8,
    order_label := 6,
    mu_label := 6.6.1.1,
    coarse_label := 3.18.1.b.1,
    psl2label := 6.6.1.1.3.18.2.a.1,
    scalar_label := 3.2.1,
    galEnd := 4.2,
    discB := 6,
    discO := 6,
    deg_mu := 1,
    level := 3,
    genus := 1,
    base_genus := 0,
    index := 18,
    fuchsian_index := 18,
    nu2 := 3,
    nu3 := 0,
    nu4 := 0,
    nu6 := 0,
    torsion := [],
    autmuO_norms := [ 3, 1, 1, 1 ],
    is_split := true,
    generators := [
        <[ 1, 0, 0, 0 ], [ 1, 1, 1, 0 ]>,
        <[ 1, 0, -1, -1 ], [ 1, 0, 0, 0 ]>,
        <[ 1, 0, 0, 0 ], [ 1, 2, 2, 0 ]>,
        <[ 1, 0, 0, 0 ], [ 2, 0, 0, 0 ]>
    ],
    ram_data_elts := [
        (1, 2)(3, 4)(5, 9)(6, 11)(7, 12)(8, 15)(10, 14)(13, 16)(17, 18),
        (1, 3)(2, 5, 10, 11)(4, 7, 14, 15)(6, 12, 18, 16)(8, 9, 17, 13),
        (1, 4, 8, 16, 17, 5)(2, 6, 13, 18, 7, 3)(9, 15, 10)(11, 14, 12)
    ],
    raw := Associative Array with index universe String structure>
```
The integer, boolean and integer[] columns are parsed, and ```raw``` holds every column as its string. A generator is a pair $\langle w, x \rangle$, $w \in \mathrm{Aut}_{\pm\mu}(O)$ and $x \in (O/N)^\times$, both in the basis of $O$ (the one stored in ```quaternion-orders.txt```). An Eichler order is named by its label: ```GeneraTableToRecords("6.30",1,3)```. The optional parameters filter the rows: ```genus```, ```fuchsindex``` (```fuchsian_index```), ```endogroup``` (```galEnd```, the label of $\mathrm{Aut}_{\pm\mu}(O)$, such as ```"4.2"```), ```torsioninvariants``` (```torsion```) and ```AutmuOnorms``` (the set of ```autmuO_norms```). Files in the older 9-column format are still read, by ```LineToRecord```.
