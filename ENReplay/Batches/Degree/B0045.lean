module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063
public import ENReplay.DegreeTransfer.Extensions
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.P003
public import ENReplay.DegreeTransfer.P005
public import ENReplay.DegreeTransfer.P006
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeDirect
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import ENReplay.Keys.P002
public import ENReplay.Keys.P004
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P009
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P012
public import ENReplay.Keys.P022
public import ENReplay.Keys.P037

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows02880

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01379 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (665461) 16777216, degreeTerms% "01379 1;01381 -1;05048 -1;05620 -1;06303 -1;06745 -1;07470 -1;08420 -1;09128 -1;09275 -1;09763 -1;09950 -1;10312 -1;10583 -1;10959 -1;11050 -1;11233 -1;11458 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01381 P002.0745;05048 P002.0735;05620 P002.0713;06303 P002.0728;06745 P002.0714;07470 P005.1854;08420 P002.0717;09128 P005.1853;09275 P002.0718;09763 P002.0749;09950 P002.0721;10312 P002.0732;10583 P002.0722;10959 P002.0747;11050 P002.0725;11233 P002.0734;11458 P002.0726"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (665461) 16777216, degreeTerms% "01379 1;01381 -1;05048 -1;05620 -1;06303 -1;06745 -1;07470 -1;08420 -1;09128 -1;09275 -1;09763 -1;09950 -1;10312 -1;10583 -1;10959 -1;11050 -1;11233 -1;11458 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01379 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2234535) 33554432, degreeTerms% "01379 1;01380 -1;07015 -1;07219 -1;07568 -1;07753 -1;09763 -2;09950 -2;10312 -2;10583 -2;10959 -1;11050 -1;11233 -1;11458 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01380 P002.0708;07015 P002.0741;07219 P002.0719;07568 P002.0731;07753 P002.0720;09763 P002.0749;09950 P002.0721;10312 P002.0732;10583 P002.0722;09763 P002.0750;09950 P002.0723;10312 P002.0748;10583 P002.0724;10959 P002.0747;11050 P002.0725;11233 P002.0734;11458 P002.0726"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04245 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-11881155) 67108864, degreeTerms% "04245 1;04250 -1;16038 -1;16095 -1;16954 -2;17250 -2;18873 -1;19350 -1;17124 -1;17336 -1;19122 -2;19632 -2;20839 -1;20971 -1;17288 -1;17345 -1;19540 -2;19650 -2;20951 -1;20994 -1;20142 -1;20422 -1;21122 -2;21165 -2;21222 -1;21256 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04250 P005.1855;16038 P005.1856;16095 P005.1857;16954 P005.1858;17250 P005.1859;16954 P005.1860;17250 P005.1861;18873 P005.1862;19350 P005.1863;17124 P005.1864;17336 P005.1865;19122 P005.1866;19632 P005.1867;19122 P005.1868;19632 P005.1869;20839 P005.1870;20971 P005.1871;17288 P005.1872;17345 P005.1873;19540 P005.1874;19650 P005.1875;19540 P005.1876;19650 P005.1877;20951 P005.1878;20994 P005.1879;20142 P005.1880;20422 P005.1881;21122 P005.1882;21165 P005.1883;21122 P005.1884;21165 P005.1885;21222 P005.1886;21256 P005.1887"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.DegreeTransfer.Extensions.x4_246_0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04245 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-5837395) 67108864, degreeTerms% "04245 1;04249 -1;16045 -1;16095 -1;16966 -2;17250 -2;18882 -1;19350 -1;17284 -1;17336 -1;19522 -2;19632 -2;20938 -1;20971 -1;17128 -1;17345 -1;19133 -2;19650 -2;20856 -1;20994 -1;20155 -1;20422 -1;21129 -2;21165 -2;21228 -1;21256 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04249 P005.1855;16045 P005.1888;16095 P005.1857;16966 P005.1889;17250 P005.1859;16966 P005.1890;17250 P005.1861;18882 P005.1891;19350 P005.1863;17284 P005.1892;17336 P005.1865;19522 P005.1893;19632 P005.1867;19522 P005.1894;19632 P005.1869;20938 P005.1895;20971 P005.1871;17128 P005.1896;17345 P005.1873;19133 P005.1897;19650 P005.1875;19133 P005.1898;19650 P005.1877;20856 P005.1899;20994 P005.1879;20155 P005.1900;20422 P005.1881;21129 P005.1901;21165 P005.1883;21129 P006.1922;21165 P005.1885;21228 P005.1903;21256 P005.1887"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.DegreeTransfer.Extensions.x4_246_1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04245 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-5201673) 67108864, degreeTerms% "04245 1;04248 -1;16871 -1;16954 -1;16966 -1;17250 -1;18837 -1;18873 -1;18882 -1;19350 -1;19032 -1;19122 -1;19522 -1;19632 -1;20812 -1;20839 -1;20938 -1;20971 -1;19043 -1;19540 -1;19133 -1;19650 -1;20821 -1;20951 -1;20856 -1;20994 -1;21095 -1;21122 -1;21129 -1;21165 -1;21185 -1;21222 -1;21228 -1;21256 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04248 P006.1920;16871 P005.1904;16954 P005.1858;16966 P005.1889;17250 P005.1859;18837 P005.1905;18873 P005.1862;18882 P005.1891;19350 P005.1863;19032 P005.1906;19122 P005.1866;19522 P005.1893;19632 P005.1867;20812 P005.1907;20839 P005.1870;20938 P005.1895;20971 P005.1871;19043 P005.1908;19540 P005.1874;19133 P005.1897;19650 P005.1875;20821 P005.1909;20951 P005.1878;20856 P005.1899;20994 P005.1879;21095 P005.1910;21122 P005.1882;21129 P005.1901;21165 P005.1883;21185 P005.1911;21222 P005.1886;21228 P005.1903;21256 P005.1887"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.DegreeTransfer.Extensions.x4_246_2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-5201673) 67108864, degreeTerms% "04245 1;04248 -1;16871 -1;16954 -1;16966 -1;17250 -1;18837 -1;18873 -1;18882 -1;19350 -1;19032 -1;19122 -1;19522 -1;19632 -1;20812 -1;20839 -1;20938 -1;20971 -1;19043 -1;19540 -1;19133 -1;19650 -1;20821 -1;20951 -1;20856 -1;20994 -1;21095 -1;21122 -1;21129 -1;21165 -1;21185 -1;21222 -1;21228 -1;21256 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04245 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2584109) 67108864, degreeTerms% "04245 1;04247 -1;17021 -1;17124 -1;17284 -1;17336 -1;19032 -2;19122 -2;19522 -2;19632 -2;20812 -1;20839 -1;20938 -1;20971 -1;20103 -1;20142 -1;20155 -1;20422 -1;21095 -2;21122 -2;21129 -2;21165 -2;21185 -1;21222 -1;21228 -1;21256 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04247 P005.1855;17021 P005.1916;17124 P005.1864;17284 P005.1892;17336 P005.1865;19032 P005.1906;19122 P005.1866;19522 P005.1893;19632 P005.1867;19032 P005.1913;19122 P005.1868;19522 P005.1894;19632 P005.1869;20812 P005.1907;20839 P005.1870;20938 P005.1895;20971 P005.1871;20103 P005.1917;20142 P005.1880;20155 P005.1900;20422 P005.1881;21095 P005.1910;21122 P005.1882;21129 P005.1901;21165 P005.1883;21095 P006.1923;21122 P005.1884;21129 P006.1922;21165 P005.1885;21185 P005.1911;21222 P005.1886;21228 P005.1903;21256 P005.1887"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.DegreeTransfer.Extensions.x4_246_4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04245 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (3183877) 67108864, degreeTerms% "04245 1;04246 -1;17025 -1;17288 -1;17128 -1;17345 -1;19043 -2;19540 -2;19133 -2;19650 -2;20821 -1;20951 -1;20856 -1;20994 -1;20103 -1;20142 -1;20155 -1;20422 -1;21095 -2;21122 -2;21129 -2;21165 -2;21185 -1;21222 -1;21228 -1;21256 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04246 P005.1855;17025 P005.1918;17288 P005.1872;17128 P005.1896;17345 P005.1873;19043 P005.1908;19540 P005.1874;19133 P005.1897;19650 P005.1875;19043 P005.1914;19540 P005.1876;19133 P005.1898;19650 P005.1877;20821 P005.1909;20951 P005.1878;20856 P005.1899;20994 P005.1879;20103 P005.1917;20142 P005.1880;20155 P005.1900;20422 P005.1881;21095 P005.1910;21122 P005.1882;21129 P005.1901;21165 P005.1883;21095 P006.1923;21122 P005.1884;21129 P006.1922;21165 P005.1885;21185 P005.1911;21222 P005.1886;21228 P005.1903;21256 P005.1887"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.DegreeTransfer.Extensions.x4_246_5 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04251 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (977279) 33554432, degreeTerms% "04251 1;04254 -1;16041 -1;16096 -1;16957 -2;17251 -2;18875 -1;19351 -1;17125 -1;17338 -2;19124 -2;19635 -4;20843 -1;20976 -2;17285 -1;19525 -2;20941 -1;20144 -1;20424 -1;21125 -2;21166 -2;21224 -1;21257 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04254 P006.1924;16041 P005.1856;16096 P005.1857;16957 P005.1858;17251 P005.1859;16957 P005.1860;17251 P005.1861;18875 P005.1862;19351 P005.1863;17125 P005.1864;17338 P005.1865;19124 P005.1866;19635 P005.1867;19124 P005.1868;19635 P005.1869;20843 P005.1870;20976 P005.1871;17285 P005.1872;17338 P005.1873;19525 P005.1874;19635 P005.1875;19525 P005.1876;19635 P005.1877;20941 P005.1878;20976 P005.1879;20144 P005.1880;20424 P005.1881;21125 P005.1882;21166 P005.1883;21125 P005.1884;21166 P005.1885;21224 P005.1886;21257 P005.1887"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.DegreeTransfer.Extensions.x4_246_0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04251 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (977279) 33554432, degreeTerms% "04251 1;04254 -1;16041 -1;16096 -1;16957 -2;17251 -2;18875 -1;19351 -1;17285 -1;17338 -2;19525 -2;19635 -4;20941 -1;20976 -2;17125 -1;19124 -2;20843 -1;20144 -1;20424 -1;21125 -2;21166 -2;21224 -1;21257 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04254 P006.1924;16041 P005.1856;16096 P005.1857;16957 P005.1858;17251 P005.1859;16957 P005.1860;17251 P005.1861;18875 P005.1862;19351 P005.1863;17125 P005.1864;17338 P005.1865;19124 P005.1866;19635 P005.1867;19124 P005.1868;19635 P005.1869;20843 P005.1870;20976 P005.1871;17285 P005.1872;17338 P005.1873;19525 P005.1874;19635 P005.1875;19525 P005.1876;19635 P005.1877;20941 P005.1878;20976 P005.1879;20144 P005.1880;20424 P005.1881;21125 P005.1882;21166 P005.1883;21125 P005.1884;21166 P005.1885;21224 P005.1886;21257 P005.1887"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.DegreeTransfer.Extensions.x4_246_0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04251 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-16426957) 67108864, degreeTerms% "04251 1;04253 -1;16872 -1;16957 -2;17251 -1;18838 -1;18875 -2;19351 -1;19034 -2;19124 -2;19525 -2;19635 -2;20814 -2;20843 -2;20941 -2;20976 -2;21097 -1;21125 -2;21166 -1;21186 -1;21224 -2;21257 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04253 P006.1925;16872 P005.1904;16957 P005.1858;16957 P005.1889;17251 P005.1859;18838 P005.1905;18875 P005.1862;18875 P005.1891;19351 P005.1863;19034 P005.1906;19124 P005.1866;19525 P005.1893;19635 P005.1867;20814 P005.1907;20843 P005.1870;20941 P005.1895;20976 P005.1871;19034 P005.1908;19525 P005.1874;19124 P005.1897;19635 P005.1875;20814 P005.1909;20941 P005.1878;20843 P005.1899;20976 P005.1879;21097 P005.1910;21125 P005.1882;21125 P005.1901;21166 P005.1883;21186 P005.1911;21224 P005.1886;21224 P005.1903;21257 P005.1887"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.DegreeTransfer.Extensions.x4_246_2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-16426957) 67108864, degreeTerms% "04251 1;04253 -1;16872 -1;16957 -2;17251 -1;18838 -1;18875 -2;19351 -1;19034 -2;19124 -2;19525 -2;19635 -2;20814 -2;20843 -2;20941 -2;20976 -2;21097 -1;21125 -2;21166 -1;21186 -1;21224 -2;21257 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04251 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (840855) 8388608, degreeTerms% "04251 1;04252 -1;17022 -1;17125 -1;17285 -1;17338 -1;19034 -2;19124 -2;19525 -2;19635 -2;20814 -1;20843 -1;20941 -1;20976 -1;20105 -1;20144 -2;20424 -1;21097 -2;21125 -4;21166 -2;21186 -1;21224 -2;21257 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04252 P006.1924;17022 P005.1916;17125 P005.1864;17285 P005.1892;17338 P005.1865;19034 P005.1906;19124 P005.1866;19525 P005.1893;19635 P005.1867;19034 P005.1913;19124 P005.1868;19525 P005.1894;19635 P005.1869;20814 P005.1907;20843 P005.1870;20941 P005.1895;20976 P005.1871;20105 P005.1917;20144 P005.1880;20144 P005.1900;20424 P005.1881;21097 P005.1910;21125 P005.1882;21125 P005.1901;21166 P005.1883;21097 P006.1923;21125 P005.1884;21125 P006.1922;21166 P005.1885;21186 P005.1911;21224 P005.1886;21224 P005.1903;21257 P005.1887"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.DegreeTransfer.Extensions.x4_246_4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04251 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (840855) 8388608, degreeTerms% "04251 1;04252 -1;17022 -1;17285 -1;17125 -1;17338 -1;19034 -2;19525 -2;19124 -2;19635 -2;20814 -1;20941 -1;20843 -1;20976 -1;20105 -1;20144 -2;20424 -1;21097 -2;21125 -4;21166 -2;21186 -1;21224 -2;21257 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04252 P006.1924;17022 P005.1916;17125 P005.1864;17285 P005.1892;17338 P005.1865;19034 P005.1906;19124 P005.1866;19525 P005.1893;19635 P005.1867;19034 P005.1913;19124 P005.1868;19525 P005.1894;19635 P005.1869;20814 P005.1907;20843 P005.1870;20941 P005.1895;20976 P005.1871;20105 P005.1917;20144 P005.1880;20144 P005.1900;20424 P005.1881;21097 P005.1910;21125 P005.1882;21125 P005.1901;21166 P005.1883;21097 P006.1923;21125 P005.1884;21125 P006.1922;21166 P005.1885;21186 P005.1911;21224 P005.1886;21224 P005.1903;21257 P005.1887"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.DegreeTransfer.Extensions.x4_246_4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00537 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-864435) 67108864, degreeTerms% "00537 1;00539 -1;01460 -1;01758 -1;02804 -2;03285 -2;03534 -1;03652 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00539 P003.0998;01460 P002.0776;01758 P002.0769;02804 P002.0777;03285 P002.0771;02804 P002.0778;03285 P002.0773;03534 P002.0779;03652 P002.0775"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 0 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows02880
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02896

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00537 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-864435) 67108864, degreeTerms% "00537 1;00539 -1;01460 -1;01758 -1;02804 -2;03285 -2;03534 -1;03652 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00539 P003.0998;01460 P002.0776;01758 P002.0769;02804 P002.0777;03285 P002.0771;02804 P002.0778;03285 P002.0773;03534 P002.0779;03652 P002.0775"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00537 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-437173) 67108864, degreeTerms% "00537 1;00538 -1;02212 -1;02804 -2;03285 -1;03268 -1;03534 -2;03652 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00538 P001.0604;02212 P002.0780;02804 P002.0777;02804 P002.0770;03285 P002.0771;03268 P002.0781;03534 P002.0779;03534 P002.0774;03652 P002.0775"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-437173) 67108864, degreeTerms% "00537 1;00538 -1;02212 -1;02804 -2;03285 -1;03268 -1;03534 -2;03652 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01453 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-808011) 67108864, degreeTerms% "01453 1;01456 -1;04258 -1;04375 -1;06408 -2;06815 -2;09182 -1;09362 -1;07630 -1;07871 -1;10416 -2;10731 -2;11484 -1;11639 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01456 P002.0776;04258 P002.0798;04375 P002.0783;06408 P002.0799;06815 P002.0785;06408 P002.0800;06815 P002.0787;09182 P002.0801;09362 P002.0789;07630 P002.0802;07871 P002.0791;10416 P002.0803;10731 P002.0793;10416 P002.0804;10731 P002.0795;11484 P002.0805;11639 P002.0797"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01453 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-338503) 16777216, degreeTerms% "01453 1;01460 -1;04130 -1;04375 -1;05691 -2;06815 -2;08482 -1;09362 -1;07300 -1;07871 -1;10056 -2;10731 -2;11304 -1;11639 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01460 P002.0776;04130 P002.0782;04375 P002.0783;05691 P002.0784;06815 P002.0785;05691 P002.0786;06815 P002.0787;08482 P002.0788;09362 P002.0789;07300 P002.0790;07871 P002.0791;10056 P002.0792;10731 P002.0793;10056 P002.0794;10731 P002.0795;11304 P002.0796;11639 P002.0797"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01453 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-234541) 33554432, degreeTerms% "01453 1;01455 -1;05266 -1;06408 -1;05691 -1;06815 -1;08395 -1;09182 -1;08482 -1;09362 -1;09804 -1;10416 -1;10056 -1;10731 -1;11079 -1;11484 -1;11304 -1;11639 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01455 P002.0806;05266 P002.0807;05691 P002.0784;06408 P002.0799;06815 P002.0785;08395 P002.0808;08482 P002.0788;09182 P002.0801;09362 P002.0789;09804 P002.0809;10056 P002.0792;10416 P002.0803;10731 P002.0793;11079 P002.0810;11304 P002.0796;11484 P002.0805;11639 P002.0797"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-234541) 33554432, degreeTerms% "01453 1;01455 -1;05266 -1;06408 -1;05691 -1;06815 -1;08395 -1;09182 -1;08482 -1;09362 -1;09804 -1;10416 -1;10056 -1;10731 -1;11079 -1;11484 -1;11304 -1;11639 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01453 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-545349) 67108864, degreeTerms% "01453 1;01454 -1;07101 -1;07630 -1;07300 -1;07871 -1;09804 -2;10416 -2;10056 -2;10731 -2;11079 -1;11484 -1;11304 -1;11639 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01454 P002.0776;07101 P002.0811;07300 P002.0790;07630 P002.0802;07871 P002.0791;09804 P002.0809;10056 P002.0792;10416 P002.0803;10731 P002.0793;09804 P002.0812;10056 P002.0794;10416 P002.0804;10731 P002.0795;11079 P002.0810;11304 P002.0796;11484 P002.0805;11639 P002.0797"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04255 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-289759) 67108864, degreeTerms% "04255 1;04258 -1;16046 -1;16097 -1;16969 -2;17254 -2;18886 -1;19355 -1;17135 -1;17352 -2;19143 -2;19660 -4;20857 -1;20995 -2;17296 -1;19550 -2;20953 -1;20166 -1;20436 -1;21131 -2;21258 -2;21333 -1;21375 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04258 P006.1940;16046 P006.1941;16097 P006.1942;16969 P006.1943;17254 P006.1944;16969 P006.1945;17254 P006.1946;18886 P006.1947;19355 P006.1948;17135 P006.1949;17352 P006.1950;19143 P006.1951;19660 P006.1952;19143 P006.1953;19660 P006.1954;20857 P006.1955;20995 P006.1956;17296 P006.1957;17352 P006.1958;19550 P006.1959;19660 P006.1960;19550 P006.1961;19660 P006.1962;20953 P006.1963;20995 P006.1964;20166 P006.1965;20436 P006.1966;21131 P006.1967;21258 P006.1968;21131 P006.1969;21258 P006.1970;21333 P006.1971;21375 P006.1972"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.DegreeTransfer.Extensions.x4_247_0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04255 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-289759) 67108864, degreeTerms% "04255 1;04258 -1;16046 -1;16097 -1;16969 -2;17254 -2;18886 -1;19355 -1;17296 -1;17352 -2;19550 -2;19660 -4;20953 -1;20995 -2;17135 -1;19143 -2;20857 -1;20166 -1;20436 -1;21131 -2;21258 -2;21333 -1;21375 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04258 P006.1940;16046 P006.1941;16097 P006.1942;16969 P006.1943;17254 P006.1944;16969 P006.1945;17254 P006.1946;18886 P006.1947;19355 P006.1948;17135 P006.1949;17352 P006.1950;19143 P006.1951;19660 P006.1952;19143 P006.1953;19660 P006.1954;20857 P006.1955;20995 P006.1956;17296 P006.1957;17352 P006.1958;19550 P006.1959;19660 P006.1960;19550 P006.1961;19660 P006.1962;20953 P006.1963;20995 P006.1964;20166 P006.1965;20436 P006.1966;21131 P006.1967;21258 P006.1968;21131 P006.1969;21258 P006.1970;21333 P006.1971;21375 P006.1972"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.DegreeTransfer.Extensions.x4_247_0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04255 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-331577) 67108864, degreeTerms% "04255 1;04257 -1;16875 -1;16969 -2;17254 -1;18842 -1;18886 -2;19355 -1;19053 -2;19143 -2;19550 -2;19660 -2;20823 -2;20857 -2;20953 -2;20995 -2;21100 -1;21131 -2;21258 -1;21289 -1;21333 -2;21375 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04257 P006.1973;16875 P006.1974;16969 P006.1943;16969 P006.1975;17254 P006.1944;18842 P006.1976;18886 P006.1947;18886 P006.1977;19355 P006.1948;19053 P006.1978;19143 P006.1951;19550 P006.1979;19660 P006.1952;20823 P006.1980;20857 P006.1955;20953 P006.1981;20995 P006.1956;19053 P006.1982;19550 P006.1959;19143 P006.1983;19660 P006.1960;20823 P006.1984;20953 P006.1963;20857 P006.1985;20995 P006.1964;21100 P006.1986;21131 P006.1967;21131 P006.1987;21258 P006.1968;21289 P006.1988;21333 P006.1971;21333 P006.1989;21375 P006.1972"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.DegreeTransfer.Extensions.x4_247_2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-331577) 67108864, degreeTerms% "04255 1;04257 -1;16875 -1;16969 -2;17254 -1;18842 -1;18886 -2;19355 -1;19053 -2;19143 -2;19550 -2;19660 -2;20823 -2;20857 -2;20953 -2;20995 -2;21100 -1;21131 -2;21258 -1;21289 -1;21333 -2;21375 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04255 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-182637) 67108864, degreeTerms% "04255 1;04256 -1;17032 -1;17135 -1;17296 -1;17352 -1;19053 -2;19143 -2;19550 -2;19660 -2;20823 -1;20857 -1;20953 -1;20995 -1;20117 -1;20166 -2;20436 -1;21100 -2;21131 -4;21258 -2;21289 -1;21333 -2;21375 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04256 P006.1940;17032 P006.1990;17135 P006.1949;17296 P006.1991;17352 P006.1950;19053 P006.1978;19143 P006.1951;19550 P006.1979;19660 P006.1952;19053 P006.1992;19143 P006.1953;19550 P006.1993;19660 P006.1954;20823 P006.1980;20857 P006.1955;20953 P006.1981;20995 P006.1956;20117 P006.1994;20166 P006.1965;20166 P006.1995;20436 P006.1966;21100 P006.1986;21131 P006.1967;21131 P006.1987;21258 P006.1968;21100 P006.1996;21131 P006.1969;21131 P006.1997;21258 P006.1970;21289 P006.1988;21333 P006.1971;21333 P006.1989;21375 P006.1972"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.DegreeTransfer.Extensions.x4_247_4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04255 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-182637) 67108864, degreeTerms% "04255 1;04256 -1;17032 -1;17296 -1;17135 -1;17352 -1;19053 -2;19550 -2;19143 -2;19660 -2;20823 -1;20953 -1;20857 -1;20995 -1;20117 -1;20166 -2;20436 -1;21100 -2;21131 -4;21258 -2;21289 -1;21333 -2;21375 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04256 P006.1940;17032 P006.1990;17135 P006.1949;17296 P006.1991;17352 P006.1950;19053 P006.1978;19143 P006.1951;19550 P006.1979;19660 P006.1952;19053 P006.1992;19143 P006.1953;19550 P006.1993;19660 P006.1954;20823 P006.1980;20857 P006.1955;20953 P006.1981;20995 P006.1956;20117 P006.1994;20166 P006.1965;20166 P006.1995;20436 P006.1966;21100 P006.1986;21131 P006.1967;21131 P006.1987;21258 P006.1968;21100 P006.1996;21131 P006.1969;21131 P006.1997;21258 P006.1970;21289 P006.1988;21333 P006.1971;21333 P006.1989;21375 P006.1972"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.DegreeTransfer.Extensions.x4_247_4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00566 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (262769) 67108864, degreeTerms% "00566 1;00573 -1;01481 -1;01773 -1;02817 -1;03305 -1;02859 -1;03321 -1;03559 -1;03684 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00573 P001.0478;01481 P002.0776;01773 P002.0769;02817 P002.0817;03305 P002.0771;02859 P002.0778;03321 P002.0773;03559 P002.0813;03684 P002.0775"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00566 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (298393) 67108864, degreeTerms% "00566 1;00569 -1;01518 -1;01773 -1;02880 -1;03305 -1;02901 -1;03321 -1;03580 -1;03684 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00569 P001.0478;01518 P002.0768;01773 P002.0769;02880 P002.0770;03305 P002.0771;02901 P002.0772;03321 P002.0773;03580 P002.0774;03684 P002.0775"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 1 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows02896
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02912

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00566 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (105489) 33554432, degreeTerms% "00566 1;00568 -1;02099 -1;02817 -1;02880 -1;03305 -1;03205 -1;03559 -1;03580 -1;03684 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00568 P001.0478;02099 P002.0780;02817 P002.0817;02880 P002.0770;03305 P002.0771;03205 P002.0781;03559 P002.0813;03580 P002.0774;03684 P002.0775"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00566 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-230865) 8388608, degreeTerms% "00566 1;00567 -1;02231 -1;02859 -1;02901 -1;03321 -1;03205 -1;03559 -1;03580 -1;03684 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00567 P001.0478;02231 P002.0814;02859 P002.0778;02901 P002.0772;03321 P002.0773;03205 P002.0781;03559 P002.0813;03580 P002.0774;03684 P002.0775"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01509 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-371237) 67108864, degreeTerms% "01509 1;01513 -1;04265 -1;04392 -1;06436 -1;06841 -1;06450 -1;06847 -1;09208 -1;09393 -1;07643 -1;07903 -1;10451 -1;10771 -1;10458 -1;10778 -1;11522 -1;11677 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01513 P002.0776;04265 P002.0818;04392 P002.0783;06436 P002.0799;06841 P002.0785;06450 P002.0800;06847 P002.0787;09208 P002.0801;09393 P002.0789;07643 P002.0819;07903 P002.0791;10451 P002.0803;10771 P002.0793;10458 P002.0804;10778 P002.0795;11522 P002.0805;11677 P002.0797"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01509 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-358491) 67108864, degreeTerms% "01509 1;01518 -1;04148 -1;04392 -1;05724 -1;06841 -1;05731 -1;06847 -1;08505 -1;09393 -1;07318 -1;07903 -1;10089 -1;10771 -1;10096 -1;10778 -1;11337 -1;11677 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01518 P002.0776;04148 P002.0782;04392 P002.0783;05724 P002.0784;06841 P002.0785;05731 P002.0786;06847 P002.0787;08505 P002.0788;09393 P002.0789;07318 P002.0790;07903 P002.0791;10089 P002.0792;10771 P002.0793;10096 P002.0794;10778 P002.0795;11337 P002.0796;11677 P002.0797"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01509 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-766969) 33554432, degreeTerms% "01509 1;01512 -1;05287 -1;06436 -1;05724 -1;06841 -1;08407 -1;09208 -1;08505 -1;09393 -1;09832 -1;10451 -1;10089 -1;10771 -1;11112 -1;11522 -1;11337 -1;11677 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01512 P002.0776;05287 P002.0807;05724 P002.0784;06436 P002.0799;06841 P002.0785;08407 P002.0808;08505 P002.0788;09208 P002.0801;09393 P002.0789;09832 P002.0809;10089 P002.0792;10451 P002.0803;10771 P002.0793;11112 P002.0810;11337 P002.0796;11522 P002.0805;11677 P002.0797"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01509 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-809241) 67108864, degreeTerms% "01509 1;01511 -1;05301 -1;06450 -1;05731 -1;06847 -1;08407 -1;09208 -1;08505 -1;09393 -1;09839 -1;10458 -1;10096 -1;10778 -1;11112 -1;11522 -1;11337 -1;11677 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01511 P002.0776;05301 P002.0816;05731 P002.0786;06450 P002.0800;06847 P002.0787;08407 P002.0808;08505 P002.0788;09208 P002.0801;09393 P002.0789;09839 P002.0812;10096 P002.0794;10458 P002.0804;10778 P002.0795;11112 P002.0810;11337 P002.0796;11522 P002.0805;11677 P002.0797"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01509 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-272295) 33554432, degreeTerms% "01509 1;01510 -1;07121 -1;07643 -1;07318 -1;07903 -1;09832 -1;10451 -1;10089 -1;10771 -1;09839 -1;10458 -1;10096 -1;10778 -1;11112 -1;11522 -1;11337 -1;11677 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01510 P002.0776;07121 P002.0811;07318 P002.0790;07643 P002.0819;07903 P002.0791;09832 P002.0809;10089 P002.0792;10451 P002.0803;10771 P002.0793;09839 P002.0812;10096 P002.0794;10458 P002.0804;10778 P002.0795;11112 P002.0810;11337 P002.0796;11522 P002.0805;11677 P002.0797"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01472 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-992441) 67108864, degreeTerms% "01472 1;01481 -1;04136 -1;04381 -1;05696 -1;06822 -1;05710 -1;06828 -1;08492 -1;09374 -1;07312 -1;07890 -1;10068 -1;10743 -1;10082 -1;10757 -1;11311 -1;11646 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01481 P002.0776;04136 P002.0782;04381 P002.0783;05696 P002.0823;06822 P002.0785;05710 P002.0786;06828 P002.0787;08492 P002.0815;09374 P002.0789;07312 P002.0790;07890 P002.0791;10068 P002.0792;10743 P002.0793;10082 P002.0794;10757 P002.0795;11311 P002.0796;11646 P002.0797"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01472 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-230003) 33554432, degreeTerms% "01472 1;01476 -1;04264 -1;04381 -1;06415 -1;06822 -1;06422 -1;06828 -1;09189 -1;09374 -1;07642 -1;07890 -1;10423 -1;10743 -1;10437 -1;10757 -1;11491 -1;11646 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01476 P002.0776;04264 P002.0798;04381 P002.0783;06415 P002.0799;06822 P002.0785;06422 P002.0800;06828 P002.0787;09189 P002.0801;09374 P002.0789;07642 P002.0802;07890 P002.0791;10423 P002.0803;10743 P002.0793;10437 P002.0804;10757 P002.0795;11491 P002.0805;11646 P002.0797"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01472 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-146807) 8388608, degreeTerms% "01472 1;01475 -1;05224 -1;05696 -1;06415 -1;06822 -1;08353 -1;08492 -1;09189 -1;09374 -1;09811 -1;10068 -1;10423 -1;10743 -1;11086 -1;11311 -1;11491 -1;11646 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01475 P002.0776;05224 P002.0807;05696 P002.0823;06415 P002.0799;06822 P002.0785;08353 P002.0808;08492 P002.0815;09189 P002.0801;09374 P002.0789;09811 P002.0809;10068 P002.0792;10423 P002.0803;10743 P002.0793;11086 P002.0810;11311 P002.0796;11491 P002.0805;11646 P002.0797"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01472 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-386965) 67108864, degreeTerms% "01472 1;01474 -1;05273 -1;05710 -1;06422 -1;06828 -1;08353 -1;08492 -1;09189 -1;09374 -1;09825 -1;10082 -1;10437 -1;10757 -1;11086 -1;11311 -1;11491 -1;11646 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01474 P002.0776;05273 P002.0816;05710 P002.0786;06422 P002.0800;06828 P002.0787;08353 P002.0808;08492 P002.0815;09189 P002.0801;09374 P002.0789;09825 P002.0812;10082 P002.0794;10437 P002.0804;10757 P002.0795;11086 P002.0810;11311 P002.0796;11491 P002.0805;11646 P002.0797"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01472 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2651991) 67108864, degreeTerms% "01472 1;01473 -1;07114 -1;07312 -1;07642 -1;07890 -1;09811 -1;10068 -1;10423 -1;10743 -1;09825 -1;10082 -1;10437 -1;10757 -1;11086 -1;11311 -1;11491 -1;11646 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01473 P002.0776;07114 P002.0811;07312 P002.0790;07642 P002.0802;07890 P002.0791;09811 P002.0809;10068 P002.0792;10423 P002.0803;10743 P002.0793;09825 P002.0812;10082 P002.0794;10437 P002.0804;10757 P002.0795;11086 P002.0810;11311 P002.0796;11491 P002.0805;11646 P002.0797"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04259 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-60739) 67108864, degreeTerms% "04259 1;04265 -1;16047 -1;16098 -1;16970 -1;17255 -1;16972 -1;17256 -1;18888 -1;19357 -1;17137 -1;17354 -1;19145 -1;19662 -1;19146 -1;19663 -1;20859 -1;20997 -1;17300 -1;17358 -1;19555 -1;19666 -1;19557 -1;19668 -1;20957 -1;21000 -1;20169 -1;20439 -1;21133 -1;21260 -1;21135 -1;21262 -1;21334 -1;21376 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04265 P006.1998;16047 P006.1941;16098 P006.1942;16970 P006.1943;17255 P006.1944;16972 P006.1945;17256 P006.1946;18888 P006.1947;19357 P006.1948;17137 P006.1949;17354 P006.1950;19145 P006.1951;19662 P006.1952;19146 P006.1953;19663 P006.1954;20859 P006.1955;20997 P006.1956;17300 P006.1957;17358 P006.1958;19555 P006.1959;19666 P006.1960;19557 P006.1961;19668 P006.1962;20957 P006.1963;21000 P006.1964;20169 P006.1965;20439 P006.1966;21133 P006.1967;21260 P006.1968;21135 P006.1969;21262 P006.1970;21334 P006.1971;21376 P006.1972"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.DegreeTransfer.Extensions.x4_247_0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04259 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (692931) 67108864, degreeTerms% "04259 1;04264 -1;16049 -1;16098 -1;16974 -1;17255 -1;16975 -1;17256 -1;18890 -1;19357 -1;17297 -1;17354 -1;19551 -1;19662 -1;19552 -1;19663 -1;20954 -1;20997 -1;17140 -1;17358 -1;19148 -1;19666 -1;19150 -1;19668 -1;20861 -1;21000 -1;20171 -1;20439 -1;21136 -1;21260 -1;21138 -1;21262 -1;21336 -1;21376 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04264 P006.1998;16049 P006.1999;16098 P006.1942;16974 P006.1975;17255 P006.1944;16975 P006.2000;17256 P006.1946;18890 P006.1977;19357 P006.1948;17297 P006.1991;17354 P006.1950;19551 P006.1979;19662 P006.1952;19552 P006.1993;19663 P006.1954;20954 P006.1981;20997 P006.1956;17140 P006.2001;17358 P006.1958;19148 P006.1983;19666 P006.1960;19150 P006.2002;19668 P006.1962;20861 P006.1985;21000 P006.1964;20171 P006.1995;20439 P006.1966;21136 P006.1987;21260 P006.1968;21138 P006.1997;21262 P006.1970;21336 P006.1989;21376 P006.1972"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.DegreeTransfer.Extensions.x4_247_1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04259 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-568045) 67108864, degreeTerms% "04259 1;04263 -1;16876 -1;16970 -1;16974 -1;17255 -1;18843 -1;18888 -1;18890 -1;19357 -1;19054 -1;19145 -1;19551 -1;19662 -1;20824 -1;20859 -1;20954 -1;20997 -1;19057 -1;19555 -1;19148 -1;19666 -1;20826 -1;20957 -1;20861 -1;21000 -1;21101 -1;21133 -1;21136 -1;21260 -1;21290 -1;21334 -1;21336 -1;21376 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04263 P006.1998;16876 P006.1974;16970 P006.1943;16974 P006.1975;17255 P006.1944;18843 P006.1976;18888 P006.1947;18890 P006.1977;19357 P006.1948;19054 P006.1978;19145 P006.1951;19551 P006.1979;19662 P006.1952;20824 P006.1980;20859 P006.1955;20954 P006.1981;20997 P006.1956;19057 P006.1982;19555 P006.1959;19148 P006.1983;19666 P006.1960;20826 P006.1984;20957 P006.1963;20861 P006.1985;21000 P006.1964;21101 P006.1986;21133 P006.1967;21136 P006.1987;21260 P006.1968;21290 P006.1988;21334 P006.1971;21336 P006.1989;21376 P006.1972"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.DegreeTransfer.Extensions.x4_247_2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04259 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-65805) 16777216, degreeTerms% "04259 1;04262 -1;16877 -1;16972 -1;16975 -1;17256 -1;18843 -1;18888 -1;18890 -1;19357 -1;19055 -1;19146 -1;19552 -1;19663 -1;20824 -1;20859 -1;20954 -1;20997 -1;19059 -1;19557 -1;19150 -1;19668 -1;20826 -1;20957 -1;20861 -1;21000 -1;21103 -1;21135 -1;21138 -1;21262 -1;21290 -1;21334 -1;21336 -1;21376 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04262 P006.1998;16877 P006.2003;16972 P006.1945;16975 P006.2000;17256 P006.1946;18843 P006.1976;18888 P006.1947;18890 P006.1977;19357 P006.1948;19055 P006.1992;19146 P006.1953;19552 P006.1993;19663 P006.1954;20824 P006.1980;20859 P006.1955;20954 P006.1981;20997 P006.1956;19059 P006.2004;19557 P006.1961;19150 P006.2002;19668 P006.1962;20826 P006.1984;20957 P006.1963;20861 P006.1985;21000 P006.1964;21103 P006.1996;21135 P006.1969;21138 P006.1997;21262 P006.1970;21290 P006.1988;21334 P006.1971;21336 P006.1989;21376 P006.1972"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.DegreeTransfer.Extensions.x4_247_3 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 3 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows02912
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02928

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04259 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (879679) 67108864, degreeTerms% "04259 1;04261 -1;17033 -1;17137 -1;17297 -1;17354 -1;19054 -1;19145 -1;19551 -1;19662 -1;19055 -1;19146 -1;19552 -1;19663 -1;20824 -1;20859 -1;20954 -1;20997 -1;20119 -1;20169 -1;20171 -1;20439 -1;21101 -1;21133 -1;21136 -1;21260 -1;21103 -1;21135 -1;21138 -1;21262 -1;21290 -1;21334 -1;21336 -1;21376 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04261 P006.1998;17033 P006.1990;17137 P006.1949;17297 P006.1991;17354 P006.1950;19054 P006.1978;19145 P006.1951;19551 P006.1979;19662 P006.1952;19055 P006.1992;19146 P006.1953;19552 P006.1993;19663 P006.1954;20824 P006.1980;20859 P006.1955;20954 P006.1981;20997 P006.1956;20119 P006.1994;20169 P006.1965;20171 P006.1995;20439 P006.1966;21101 P006.1986;21133 P006.1967;21136 P006.1987;21260 P006.1968;21103 P006.1996;21135 P006.1969;21138 P006.1997;21262 P006.1970;21290 P006.1988;21334 P006.1971;21336 P006.1989;21376 P006.1972"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.DegreeTransfer.Extensions.x4_247_4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04259 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (45543) 16777216, degreeTerms% "04259 1;04260 -1;17036 -1;17300 -1;17140 -1;17358 -1;19057 -1;19555 -1;19148 -1;19666 -1;19059 -1;19557 -1;19150 -1;19668 -1;20826 -1;20957 -1;20861 -1;21000 -1;20119 -1;20169 -1;20171 -1;20439 -1;21101 -1;21133 -1;21136 -1;21260 -1;21103 -1;21135 -1;21138 -1;21262 -1;21290 -1;21334 -1;21336 -1;21376 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04260 P006.1998;17036 P006.2005;17300 P006.1957;17140 P006.2001;17358 P006.1958;19057 P006.1982;19555 P006.1959;19148 P006.1983;19666 P006.1960;19059 P006.2004;19557 P006.1961;19150 P006.2002;19668 P006.1962;20826 P006.1984;20957 P006.1963;20861 P006.1985;21000 P006.1964;20119 P006.1994;20169 P006.1965;20171 P006.1995;20439 P006.1966;21101 P006.1986;21133 P006.1967;21136 P006.1987;21260 P006.1968;21103 P006.1996;21135 P006.1969;21138 P006.1997;21262 P006.1970;21290 P006.1988;21334 P006.1971;21336 P006.1989;21376 P006.1972"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.DegreeTransfer.Extensions.x4_247_5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01490 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-28625) 8388608, degreeTerms% "01490 1;01497 -1;04142 -1;04386 -1;05717 -2;06834 -2;08498 -1;09380 -1;07306 -1;07883 -1;10075 -2;10750 -2;11317 -1;11652 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01497 P002.0776;04142 P002.0782;04386 P002.0783;05717 P002.0784;06834 P002.0785;05717 P002.0786;06834 P002.0787;08498 P002.0788;09380 P002.0789;07306 P002.0790;07883 P002.0791;10075 P002.0792;10750 P002.0793;10075 P002.0794;10750 P002.0795;11317 P002.0796;11652 P002.0797"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01490 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-222537) 67108864, degreeTerms% "01490 1;01493 -1;04270 -1;04386 -1;06429 -2;06834 -2;09195 -1;09380 -1;07635 -1;07883 -1;10430 -2;10750 -2;11497 -1;11652 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01493 P002.0776;04270 P002.0798;04386 P002.0783;06429 P002.0799;06834 P002.0785;06429 P002.0800;06834 P002.0787;09195 P002.0801;09380 P002.0789;07635 P002.0802;07883 P002.0791;10430 P002.0803;10750 P002.0793;10430 P002.0804;10750 P002.0795;11497 P002.0805;11652 P002.0797"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01490 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-92337) 16777216, degreeTerms% "01490 1;01492 -1;05280 -1;05717 -1;06429 -1;06834 -1;08401 -1;08498 -1;09195 -1;09380 -1;09818 -1;10075 -1;10430 -1;10750 -1;11092 -1;11317 -1;11497 -1;11652 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01492 P002.0806;05280 P002.0807;05717 P002.0784;06429 P002.0799;06834 P002.0785;08401 P002.0808;08498 P002.0788;09195 P002.0801;09380 P002.0789;09818 P002.0809;10075 P002.0792;10430 P002.0803;10750 P002.0793;11092 P002.0810;11317 P002.0796;11497 P002.0805;11652 P002.0797"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-92337) 16777216, degreeTerms% "01490 1;01492 -1;05280 -1;05717 -1;06429 -1;06834 -1;08401 -1;08498 -1;09195 -1;09380 -1;09818 -1;10075 -1;10430 -1;10750 -1;11092 -1;11317 -1;11497 -1;11652 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01490 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-370559) 67108864, degreeTerms% "01490 1;01491 -1;07107 -1;07306 -1;07635 -1;07883 -1;09818 -2;10075 -2;10430 -2;10750 -2;11092 -1;11317 -1;11497 -1;11652 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01491 P002.0776;07107 P002.0811;07306 P002.0790;07635 P002.0802;07883 P002.0791;09818 P002.0809;10075 P002.0792;10430 P002.0803;10750 P002.0793;09818 P002.0812;10075 P002.0794;10430 P002.0804;10750 P002.0795;11092 P002.0810;11317 P002.0796;11497 P002.0805;11652 P002.0797"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04266 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-47129) 33554432, degreeTerms% "04266 1;04271 -1;16048 -1;16099 -1;16973 -2;17257 -2;18889 -1;19358 -1;17138 -1;17355 -1;19147 -2;19664 -2;20860 -1;20998 -1;17299 -1;17357 -1;19556 -2;19667 -2;20958 -1;21001 -1;20168 -1;20438 -1;21134 -2;21261 -2;21335 -1;21377 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04271 P006.1998;16048 P006.1941;16099 P006.1942;16973 P006.1943;17257 P006.1944;16973 P006.1945;17257 P006.1946;18889 P006.1947;19358 P006.1948;17138 P006.1949;17355 P006.1950;19147 P006.1951;19664 P006.1952;19147 P006.1953;19664 P006.1954;20860 P006.1955;20998 P006.1956;17299 P006.1957;17357 P006.1958;19556 P006.1959;19667 P006.1960;19556 P006.1961;19667 P006.1962;20958 P006.1963;21001 P006.1964;20168 P006.1965;20438 P006.1966;21134 P006.1967;21261 P006.1968;21134 P006.1969;21261 P006.1970;21335 P006.1971;21377 P006.1972"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.DegreeTransfer.Extensions.x4_247_0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04266 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-143063) 33554432, degreeTerms% "04266 1;04270 -1;16050 -1;16099 -1;16976 -2;17257 -2;18891 -1;19358 -1;17298 -1;17355 -1;19553 -2;19664 -2;20955 -1;20998 -1;17139 -1;17357 -1;19149 -2;19667 -2;20862 -1;21001 -1;20170 -1;20438 -1;21137 -2;21261 -2;21337 -1;21377 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04270 P006.1998;16050 P006.1999;16099 P006.1942;16976 P006.1975;17257 P006.1944;16976 P006.2000;17257 P006.1946;18891 P006.1977;19358 P006.1948;17298 P006.1991;17355 P006.1950;19553 P006.1979;19664 P006.1952;19553 P006.1993;19664 P006.1954;20955 P006.1981;20998 P006.1956;17139 P006.2001;17357 P006.1958;19149 P006.1983;19667 P006.1960;19149 P006.2002;19667 P006.1962;20862 P006.1985;21001 P006.1964;20170 P006.1995;20438 P006.1966;21137 P006.1987;21261 P006.1968;21137 P006.1997;21261 P006.1970;21337 P006.1989;21377 P006.1972"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.DegreeTransfer.Extensions.x4_247_1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04266 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (109073) 67108864, degreeTerms% "04266 1;04269 -1;16878 -1;16973 -1;16976 -1;17257 -1;18844 -1;18889 -1;18891 -1;19358 -1;19056 -1;19147 -1;19553 -1;19664 -1;20825 -1;20860 -1;20955 -1;20998 -1;19058 -1;19556 -1;19149 -1;19667 -1;20827 -1;20958 -1;20862 -1;21001 -1;21102 -1;21134 -1;21137 -1;21261 -1;21291 -1;21335 -1;21337 -1;21377 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04269 P006.2006;16878 P006.1974;16973 P006.1943;16976 P006.1975;17257 P006.1944;18844 P006.1976;18889 P006.1947;18891 P006.1977;19358 P006.1948;19056 P006.1978;19147 P006.1951;19553 P006.1979;19664 P006.1952;20825 P006.1980;20860 P006.1955;20955 P006.1981;20998 P006.1956;19058 P006.1982;19556 P006.1959;19149 P006.1983;19667 P006.1960;20827 P006.1984;20958 P006.1963;20862 P006.1985;21001 P006.1964;21102 P006.1986;21134 P006.1967;21137 P006.1987;21261 P006.1968;21291 P006.1988;21335 P006.1971;21337 P006.1989;21377 P006.1972"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.DegreeTransfer.Extensions.x4_247_2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (109073) 67108864, degreeTerms% "04266 1;04269 -1;16878 -1;16973 -1;16976 -1;17257 -1;18844 -1;18889 -1;18891 -1;19358 -1;19056 -1;19147 -1;19553 -1;19664 -1;20825 -1;20860 -1;20955 -1;20998 -1;19058 -1;19556 -1;19149 -1;19667 -1;20827 -1;20958 -1;20862 -1;21001 -1;21102 -1;21134 -1;21137 -1;21261 -1;21291 -1;21335 -1;21337 -1;21377 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04266 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-264495) 67108864, degreeTerms% "04266 1;04268 -1;17034 -1;17138 -1;17298 -1;17355 -1;19056 -2;19147 -2;19553 -2;19664 -2;20825 -1;20860 -1;20955 -1;20998 -1;20118 -1;20168 -1;20170 -1;20438 -1;21102 -2;21134 -2;21137 -2;21261 -2;21291 -1;21335 -1;21337 -1;21377 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04268 P006.1998;17034 P006.1990;17138 P006.1949;17298 P006.1991;17355 P006.1950;19056 P006.1978;19147 P006.1951;19553 P006.1979;19664 P006.1952;19056 P006.1992;19147 P006.1953;19553 P006.1993;19664 P006.1954;20825 P006.1980;20860 P006.1955;20955 P006.1981;20998 P006.1956;20118 P006.1994;20168 P006.1965;20170 P006.1995;20438 P006.1966;21102 P006.1986;21134 P006.1967;21137 P006.1987;21261 P006.1968;21102 P006.1996;21134 P006.1969;21137 P006.1997;21261 P006.1970;21291 P006.1988;21335 P006.1971;21337 P006.1989;21377 P006.1972"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.DegreeTransfer.Extensions.x4_247_4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04266 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (287165) 33554432, degreeTerms% "04266 1;04267 -1;17035 -1;17299 -1;17139 -1;17357 -1;19058 -2;19556 -2;19149 -2;19667 -2;20827 -1;20958 -1;20862 -1;21001 -1;20118 -1;20168 -1;20170 -1;20438 -1;21102 -2;21134 -2;21137 -2;21261 -2;21291 -1;21335 -1;21337 -1;21377 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04267 P006.1998;17035 P006.2005;17299 P006.1957;17139 P006.2001;17357 P006.1958;19058 P006.1982;19556 P006.1959;19149 P006.1983;19667 P006.1960;19058 P006.2004;19556 P006.1961;19149 P006.2002;19667 P006.1962;20827 P006.1984;20958 P006.1963;20862 P006.1985;21001 P006.1964;20118 P006.1994;20168 P006.1965;20170 P006.1995;20438 P006.1966;21102 P006.1986;21134 P006.1967;21137 P006.1987;21261 P006.1968;21102 P006.1996;21134 P006.1969;21137 P006.1997;21261 P006.1970;21291 P006.1988;21335 P006.1971;21337 P006.1989;21377 P006.1972"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.DegreeTransfer.Extensions.x4_247_5 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00601 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-131913) 8388608, degreeTerms% "00601 1;00608 -1;01539 -1;01789 -1;02803 -1;03354 -1;02942 -1;03478 -1;03532 -1;03716 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00608 P001.0478;01539 P002.0776;01789 P002.0769;02803 P002.0817;03354 P002.0771;02942 P002.0820;03478 P002.0773;03532 P002.0835;03716 P002.0834"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00601 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-164815) 16777216, degreeTerms% "00601 1;00604 -1;01676 -1;01789 -1;03032 -1;03354 -1;03074 -1;03478 -1;03614 -1;03716 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00604 P001.0478;01676 P002.0768;01789 P002.0769;03032 P002.0821;03354 P002.0771;03074 P002.0772;03478 P002.0773;03614 P002.0822;03716 P002.0834"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00601 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-15843) 1048576, degreeTerms% "00601 1;00603 -1;02041 -1;02803 -1;03032 -1;03354 -1;03097 -1;03532 -1;03614 -1;03716 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00603 P001.0478;02041 P002.0780;02803 P002.0817;03032 P002.0821;03354 P002.0771;03097 P002.0781;03532 P002.0835;03614 P002.0822;03716 P002.0834"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 2 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows02928
end
