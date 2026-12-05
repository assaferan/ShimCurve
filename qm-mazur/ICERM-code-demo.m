/*
Reading a row of the genera tables (GeneraTableToRecords, run from the root of
the repository). The H built below from Hgens is not a row of the current
table: no row of genera-D6-deg1-k1-N4.m has a subgroup conjugate to it in G.

s:=GeneraTableToRecords(6,1,4 : torsioninvariants:=[2], genus:=0, fuchsindex:=6)[1];
s`label; s`generators; s`ram_data_elts; s`is_split; s`autmuO_norms;
6.6.1.1.4.6.0.d.1
[
    <[ 1, 0, 0, 0 ], [ 1, 3, 1, 0 ]>,
    <[ 1, 0, 0, 0 ], [ 3, 0, 3, 3 ]>,
    <[ 0, 0, 1, -1 ], [ 1, 0, 0, 0 ]>,
    <[ 1, 0, 0, 0 ], [ 1, 0, 3, 3 ]>,
    <[ 1, 0, 0, 0 ], [ 3, 0, 0, 0 ]>,
    <[ 1, 0, 0, 0 ], [ 3, 2, 3, 1 ]>,
    <[ -2, 2, 3, -1 ], [ 3, 1, 0, 1 ]>
]
[
    (1, 2)(3, 6)(4, 5),
    (1, 3, 2, 5),
    (1, 4, 5)(2, 6, 3)
]
false
[ 2, 6, 1, 1, 1, 1, 1 ]
*/


B<i,j,k>:=QuaternionAlgebra< Rationals() | 3,-1 >;
O:=QuaternionOrder([ 1, 1/2 + 1/2*i + 1/2*j + 1/2*k, 1/2 - 1/2*i + 1/2*j - 1/2*k, 1/2 - 1/2*i - 1/2*j + 1/2*k ]);
N:=4;
Ocirc:=EnhancedSemidirectProduct(O : N:=4);

tr,mu:=HasPolarizedElementOfDegree(O,1);
mu;
assert mu^2 eq -6;
IsTwisting(O,mu);
AutmuO:=Aut(O,mu);
AutmuO;


Hgens:=[ Ocirc!< 1, [ 1, 0, 2, 0 ] >, Ocirc!< 1, [ 3, 1, 0, 1 ] >, Ocirc!< 1, [ 1, 2, 2, 0 ] >, Ocirc!< 1, [ 3, 0, 3, 3 ] >, Ocirc!< 1, [ 3, 2, 3, 1 ] >, Ocirc!< 1, [ 3, 0, 0, 0 ] >, Ocirc!< -3*j + k, [ 2, 0, 1, 0 ] > ];
HgensGL4:=[ EnhancedElementInGL4modN(g,N) : g in Hgens ];
HGL4:=sub< GL(4,ResidueClassRing(N)) | HgensGL4 >;

EnhancedElementRecord(Hgens[2]);

FixedSubspace(HGL4);

G:=EnhancedImageGL4(AutmuO,O,N);
elliptic:=EnhancedEllipticElements(O,mu);
elliptic; 

mon:=EnhancedRamificationData(HGL4,G,O,mu);
mon;
EnhancedGenus(mon);

X,phi:=BelyiMap(mon);
BelyiMap:=LFT(phi,[3,2,1]);

GeneratePQMCurves(6 : BelyiMap:=BelyiMap, MestreIsSplit:=true, LinYang:=false, global:=true);



