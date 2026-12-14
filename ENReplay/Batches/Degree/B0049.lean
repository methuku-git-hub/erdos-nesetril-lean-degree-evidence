module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import ENReplay.DegreeTransfer.Extensions
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.P006
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeDirect
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import ENReplay.Keys.P004
public import ENReplay.Keys.P009
public import ENReplay.Keys.P010
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P022
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P037

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows03136

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01755 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-398925) 67108864, degreeTerms% "01755 1;01756 -1;07478 -1;07872 -1;07871 -1;08140 -1;10975 -2;11261 -2;11260 -2;11610 -2;11775 -1;11836 -1;11835 -1;11907 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01756 P002.0896;07478 P002.0897;07871 P002.0882;07872 P002.0898;08140 P002.0883;10975 P002.0899;11260 P002.0886;11261 P002.0900;11610 P002.0887;10975 P002.0901;11260 P002.0890;11261 P002.0902;11610 P002.0891;11775 P002.0903;11835 P002.0894;11836 P002.0904;11907 P002.0895"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-398925) 67108864, degreeTerms% "01755 1;01756 -1;07478 -1;07872 -1;07871 -1;08140 -1;10975 -2;11261 -2;11260 -2;11610 -2;11775 -1;11836 -1;11835 -1;11907 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def row2 : WeightedRow := ⟨mkRat (-398925) 67108864, degreeTerms% "01755 1;01756 -1;07478 -1;07872 -1;07871 -1;08140 -1;10975 -2;11261 -2;11260 -2;11610 -2;11775 -1;11836 -1;11835 -1;11907 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04372 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-161971) 16777216, degreeTerms% "04372 1;04376 -1;16075 -1;16117 -1;17197 -3;17418 -3;19293 -3;19844 -3;20914 -1;21068 -1;17497 -1;17592 -1;20314 -3;20598 -3;21229 -3;21351 -3;21450 -1;21502 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04376 P002.0880;16075 P006.2106;16117 P006.2107;17197 P006.2108;17418 P006.2109;17197 P006.2110;17418 P006.2111;19293 P006.2112;19844 P006.2113;17197 P006.2114;17418 P006.2115;19293 P006.2116;19844 P006.2117;19293 P006.2118;19844 P006.2119;20914 P006.2120;21068 P006.2121;17497 P006.2122;17592 P006.2123;20314 P006.2124;20598 P006.2125;20314 P006.2126;20598 P006.2127;21229 P006.2128;21351 P006.2129;20314 P006.2130;20598 P006.2131;21229 P006.2132;21351 P006.2133;21229 P006.2134;21351 P006.2135;21450 P006.2136;21502 P006.2137"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.DegreeTransfer.Extensions.x4_255_0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04372 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (336185) 67108864, degreeTerms% "04372 1;04375 -1;16097 -1;16117 -1;17352 -3;17418 -3;19760 -3;19844 -3;21041 -1;21068 -1;17553 -1;17592 -1;20502 -3;20598 -3;21300 -3;21351 -3;21477 -1;21502 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04375 P002.0880;16097 P006.2138;16117 P006.2107;17352 P006.2139;17418 P006.2109;17352 P006.2140;17418 P006.2111;19760 P006.2141;19844 P006.2113;17352 P006.2142;17418 P006.2115;19760 P006.2143;19844 P006.2117;19760 P006.2144;19844 P006.2119;21041 P006.2145;21068 P006.2121;17553 P006.2146;17592 P006.2123;20502 P006.2147;20598 P006.2125;20502 P006.2148;20598 P006.2127;21300 P006.2149;21351 P006.2129;20502 P006.2150;20598 P006.2131;21300 P006.2151;21351 P006.2133;21300 P006.2152;21351 P006.2135;21477 P006.2153;21502 P006.2137"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.DegreeTransfer.Extensions.x4_255_1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04372 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-186893) 67108864, degreeTerms% "04372 1;04374 -1;17080 -1;17197 -1;17352 -1;17418 -1;19225 -2;19293 -2;19760 -2;19844 -2;20893 -1;20914 -1;21041 -1;21068 -1;20236 -1;20314 -1;20502 -1;20598 -1;21187 -2;21229 -2;21300 -2;21351 -2;21416 -1;21450 -1;21477 -1;21502 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04374 P006.2154;17080 P006.2155;17197 P006.2108;17352 P006.2139;17418 P006.2109;19225 P006.2156;19293 P006.2112;19760 P006.2141;19844 P006.2113;19225 P006.2157;19293 P006.2116;19760 P006.2143;19844 P006.2117;20893 P006.2158;20914 P006.2120;21041 P006.2145;21068 P006.2121;20236 P006.2159;20314 P006.2124;20502 P006.2147;20598 P006.2125;21187 P006.2160;21229 P006.2128;21300 P006.2149;21351 P006.2129;21187 P006.2161;21229 P006.2132;21300 P006.2151;21351 P006.2133;21416 P006.2162;21450 P006.2136;21477 P006.2153;21502 P006.2137"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.DegreeTransfer.Extensions.x4_255_2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-186893) 67108864, degreeTerms% "04372 1;04374 -1;17080 -1;17197 -1;17352 -1;17418 -1;19225 -2;19293 -2;19760 -2;19844 -2;20893 -1;20914 -1;21041 -1;21068 -1;20236 -1;20314 -1;20502 -1;20598 -1;21187 -2;21229 -2;21300 -2;21351 -2;21416 -1;21450 -1;21477 -1;21502 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def row7 : WeightedRow := ⟨mkRat (-186893) 67108864, degreeTerms% "04372 1;04374 -1;17080 -1;17197 -1;17352 -1;17418 -1;19225 -2;19293 -2;19760 -2;19844 -2;20893 -1;20914 -1;21041 -1;21068 -1;20236 -1;20314 -1;20502 -1;20598 -1;21187 -2;21229 -2;21300 -2;21351 -2;21416 -1;21450 -1;21477 -1;21502 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04372 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-180303) 33554432, degreeTerms% "04372 1;04373 -1;17465 -1;17497 -1;17553 -1;17592 -1;20236 -3;20314 -3;20502 -3;20598 -3;21187 -3;21229 -3;21300 -3;21351 -3;21416 -1;21450 -1;21477 -1;21502 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04373 P002.0880;17465 P006.2163;17497 P006.2122;17553 P006.2146;17592 P006.2123;20236 P006.2159;20314 P006.2124;20502 P006.2147;20598 P006.2125;20236 P006.2164;20314 P006.2126;20502 P006.2148;20598 P006.2127;21187 P006.2160;21229 P006.2128;21300 P006.2149;21351 P006.2129;20236 P006.2165;20314 P006.2130;20502 P006.2150;20598 P006.2131;21187 P006.2161;21229 P006.2132;21300 P006.2151;21351 P006.2133;21187 P006.2166;21229 P006.2134;21300 P006.2152;21351 P006.2135;21416 P006.2162;21450 P006.2136;21477 P006.2153;21502 P006.2137"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.DegreeTransfer.Extensions.x4_255_5 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01770 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (17061) 8388608, degreeTerms% "01770 1;01774 -1;04382 -1;04473 -1;07878 -1;08146 -1;07891 -2;08152 -2;11274 -2;11623 -2;11280 -1;11629 -1;11846 -1;11917 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01774 P002.0769;04382 P002.0880;04473 P002.0881;07878 P002.0882;08146 P002.0883;07891 P002.0884;08152 P002.0885;11274 P002.0886;11623 P002.0887;07891 P002.0888;08152 P002.0889;11274 P002.0890;11623 P002.0891;11280 P002.0892;11629 P002.0893;11846 P002.0894;11917 P002.0895"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01770 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-170279) 33554432, degreeTerms% "01770 1;01773 -1;04392 -1;04473 -1;07896 -1;08146 -1;07903 -2;08152 -2;11286 -2;11623 -2;11292 -1;11629 -1;11851 -1;11917 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01773 P002.0769;04392 P002.0905;04473 P002.0881;07896 P002.0898;08146 P002.0883;07903 P002.0906;08152 P002.0885;11286 P002.0900;11623 P002.0887;07903 P002.0907;08152 P002.0889;11286 P002.0902;11623 P002.0891;11292 P002.0908;11629 P002.0893;11851 P002.0904;11917 P002.0895"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01770 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (76153) 33554432, degreeTerms% "01770 1;01772 -1;07484 -1;07878 -1;07896 -1;08146 -1;10982 -2;11274 -2;11286 -2;11623 -2;11781 -1;11846 -1;11851 -1;11917 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01772 P002.0769;07484 P002.0897;07878 P002.0882;07896 P002.0898;08146 P002.0883;10982 P002.0899;11274 P002.0886;11286 P002.0900;11623 P002.0887;10982 P002.0901;11274 P002.0890;11286 P002.0902;11623 P002.0891;11781 P002.0903;11846 P002.0894;11851 P002.0904;11917 P002.0895"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01770 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-172475) 16777216, degreeTerms% "01770 1;01771 -1;07491 -1;07891 -1;07903 -1;08152 -1;10982 -1;11274 -1;11286 -1;11623 -1;10988 -1;11280 -1;11292 -1;11629 -1;11781 -1;11846 -1;11851 -1;11917 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01771 P002.0909;07491 P002.0910;07891 P002.0884;07903 P002.0906;08152 P002.0885;10982 P002.0899;11274 P002.0886;11286 P002.0900;11623 P002.0887;10988 P002.0911;11280 P002.0892;11292 P002.0908;11629 P002.0893;11781 P002.0903;11846 P002.0894;11851 P002.0904;11917 P002.0895"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-172475) 16777216, degreeTerms% "01770 1;01771 -1;07491 -1;07891 -1;07903 -1;08152 -1;10982 -1;11274 -1;11286 -1;11623 -1;10988 -1;11280 -1;11292 -1;11629 -1;11781 -1;11846 -1;11851 -1;11917 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04377 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-568861) 33554432, degreeTerms% "04377 1;04382 -1;16076 -1;16118 -1;17198 -1;17419 -1;17200 -2;17420 -2;19295 -2;19846 -2;19296 -1;19847 -1;20916 -1;21070 -1;17499 -1;17595 -1;20316 -1;20600 -1;20318 -2;20602 -2;21231 -2;21353 -2;21233 -1;21355 -1;21451 -1;21503 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04382 P002.0880;16076 P006.2106;16118 P006.2107;17198 P006.2108;17419 P006.2109;17200 P006.2110;17420 P006.2111;19295 P006.2112;19846 P006.2113;17200 P006.2114;17420 P006.2115;19295 P006.2116;19846 P006.2117;19296 P006.2118;19847 P006.2119;20916 P006.2120;21070 P006.2121;17499 P006.2122;17595 P006.2123;20316 P006.2124;20600 P006.2125;20318 P006.2126;20602 P006.2127;21231 P006.2128;21353 P006.2129;20318 P006.2130;20602 P006.2131;21231 P006.2132;21353 P006.2133;21233 P006.2134;21355 P006.2135;21451 P006.2136;21503 P006.2137"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.DegreeTransfer.Extensions.x4_255_0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04377 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-151897) 16777216, degreeTerms% "04377 1;04381 -1;16098 -1;16118 -1;17353 -1;17419 -1;17354 -2;17420 -2;19761 -2;19846 -2;19762 -1;19847 -1;21042 -1;21070 -1;17555 -1;17595 -1;20503 -1;20600 -1;20505 -2;20602 -2;21301 -2;21353 -2;21303 -1;21355 -1;21478 -1;21503 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04381 P002.0880;16098 P006.2138;16118 P006.2107;17353 P006.2139;17419 P006.2109;17354 P006.2140;17420 P006.2111;19761 P006.2141;19846 P006.2113;17354 P006.2142;17420 P006.2115;19761 P006.2143;19846 P006.2117;19762 P006.2144;19847 P006.2119;21042 P006.2145;21070 P006.2121;17555 P006.2146;17595 P006.2123;20503 P006.2147;20600 P006.2125;20505 P006.2148;20602 P006.2127;21301 P006.2149;21353 P006.2129;20505 P006.2150;20602 P006.2131;21301 P006.2151;21353 P006.2133;21303 P006.2152;21355 P006.2135;21478 P006.2153;21503 P006.2137"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.DegreeTransfer.Extensions.x4_255_1 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows03136
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03152

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04377 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-223223) 33554432, degreeTerms% "04377 1;04380 -1;17081 -1;17198 -1;17353 -1;17419 -1;19226 -2;19295 -2;19761 -2;19846 -2;20894 -1;20916 -1;21042 -1;21070 -1;20237 -1;20316 -1;20503 -1;20600 -1;21188 -2;21231 -2;21301 -2;21353 -2;21417 -1;21451 -1;21478 -1;21503 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04380 P002.0880;17081 P006.2155;17198 P006.2108;17353 P006.2139;17419 P006.2109;19226 P006.2156;19295 P006.2112;19761 P006.2141;19846 P006.2113;19226 P006.2157;19295 P006.2116;19761 P006.2143;19846 P006.2117;20894 P006.2158;20916 P006.2120;21042 P006.2145;21070 P006.2121;20237 P006.2159;20316 P006.2124;20503 P006.2147;20600 P006.2125;21188 P006.2160;21231 P006.2128;21301 P006.2149;21353 P006.2129;21188 P006.2161;21231 P006.2132;21301 P006.2151;21353 P006.2133;21417 P006.2162;21451 P006.2136;21478 P006.2153;21503 P006.2137"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.DegreeTransfer.Extensions.x4_255_2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04377 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-291787) 16777216, degreeTerms% "04377 1;04379 -1;17082 -1;17200 -1;17354 -1;17420 -1;19226 -1;19295 -1;19761 -1;19846 -1;19227 -1;19296 -1;19762 -1;19847 -1;20894 -1;20916 -1;21042 -1;21070 -1;20239 -1;20318 -1;20505 -1;20602 -1;21188 -1;21231 -1;21301 -1;21353 -1;21190 -1;21233 -1;21303 -1;21355 -1;21417 -1;21451 -1;21478 -1;21503 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04379 P006.2167;17082 P006.2168;17200 P006.2110;17354 P006.2140;17420 P006.2111;19226 P006.2156;19295 P006.2112;19761 P006.2141;19846 P006.2113;19227 P006.2169;19296 P006.2118;19762 P006.2144;19847 P006.2119;20894 P006.2158;20916 P006.2120;21042 P006.2145;21070 P006.2121;20239 P006.2164;20318 P006.2126;20505 P006.2148;20602 P006.2127;21188 P006.2160;21231 P006.2128;21301 P006.2149;21353 P006.2129;21190 P006.2166;21233 P006.2134;21303 P006.2152;21355 P006.2135;21417 P006.2162;21451 P006.2136;21478 P006.2153;21503 P006.2137"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.DegreeTransfer.Extensions.x4_255_3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-291787) 16777216, degreeTerms% "04377 1;04379 -1;17082 -1;17200 -1;17354 -1;17420 -1;19226 -1;19295 -1;19761 -1;19846 -1;19227 -1;19296 -1;19762 -1;19847 -1;20894 -1;20916 -1;21042 -1;21070 -1;20239 -1;20318 -1;20505 -1;20602 -1;21188 -1;21231 -1;21301 -1;21353 -1;21190 -1;21233 -1;21303 -1;21355 -1;21417 -1;21451 -1;21478 -1;21503 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04377 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-43391) 8388608, degreeTerms% "04377 1;04378 -1;17467 -1;17499 -1;17555 -1;17595 -1;20237 -1;20316 -1;20503 -1;20600 -1;20239 -2;20318 -2;20505 -2;20602 -2;21188 -2;21231 -2;21301 -2;21353 -2;21190 -1;21233 -1;21303 -1;21355 -1;21417 -1;21451 -1;21478 -1;21503 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04378 P002.0880;17467 P006.2163;17499 P006.2122;17555 P006.2146;17595 P006.2123;20237 P006.2159;20316 P006.2124;20503 P006.2147;20600 P006.2125;20239 P006.2164;20318 P006.2126;20505 P006.2148;20602 P006.2127;21188 P006.2160;21231 P006.2128;21301 P006.2149;21353 P006.2129;20239 P006.2165;20318 P006.2130;20505 P006.2150;20602 P006.2131;21188 P006.2161;21231 P006.2132;21301 P006.2151;21353 P006.2133;21190 P006.2166;21233 P006.2134;21303 P006.2152;21355 P006.2135;21417 P006.2162;21451 P006.2136;21478 P006.2153;21503 P006.2137"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.DegreeTransfer.Extensions.x4_255_5 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04383 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (521057) 67108864, degreeTerms% "04383 1;04387 -1;16077 -1;16119 -1;17201 -3;17421 -3;19297 -3;19848 -3;20917 -1;21071 -1;17498 -1;17594 -1;20317 -3;20601 -3;21232 -3;21354 -3;21452 -1;21504 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04387 P002.0880;16077 P006.2106;16119 P006.2107;17201 P006.2108;17421 P006.2109;17201 P006.2110;17421 P006.2111;19297 P006.2112;19848 P006.2113;17201 P006.2114;17421 P006.2115;19297 P006.2116;19848 P006.2117;19297 P006.2118;19848 P006.2119;20917 P006.2120;21071 P006.2121;17498 P006.2122;17594 P006.2123;20317 P006.2124;20601 P006.2125;20317 P006.2126;20601 P006.2127;21232 P006.2128;21354 P006.2129;20317 P006.2130;20601 P006.2131;21232 P006.2132;21354 P006.2133;21232 P006.2134;21354 P006.2135;21452 P006.2136;21504 P006.2137"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.DegreeTransfer.Extensions.x4_255_0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04383 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-194851) 33554432, degreeTerms% "04383 1;04386 -1;16099 -1;16119 -1;17355 -3;17421 -3;19763 -3;19848 -3;21043 -1;21071 -1;17554 -1;17594 -1;20504 -3;20601 -3;21302 -3;21354 -3;21479 -1;21504 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04386 P002.0880;16099 P006.2138;16119 P006.2107;17355 P006.2139;17421 P006.2109;17355 P006.2140;17421 P006.2111;19763 P006.2141;19848 P006.2113;17355 P006.2142;17421 P006.2115;19763 P006.2143;19848 P006.2117;19763 P006.2144;19848 P006.2119;21043 P006.2145;21071 P006.2121;17554 P006.2146;17594 P006.2123;20504 P006.2147;20601 P006.2125;20504 P006.2148;20601 P006.2127;21302 P006.2149;21354 P006.2129;20504 P006.2150;20601 P006.2131;21302 P006.2151;21354 P006.2133;21302 P006.2152;21354 P006.2135;21479 P006.2153;21504 P006.2137"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.DegreeTransfer.Extensions.x4_255_1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04383 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (146245) 67108864, degreeTerms% "04383 1;04385 -1;17083 -1;17201 -1;17355 -1;17421 -1;19228 -2;19297 -2;19763 -2;19848 -2;20895 -1;20917 -1;21043 -1;21071 -1;20238 -1;20317 -1;20504 -1;20601 -1;21189 -2;21232 -2;21302 -2;21354 -2;21418 -1;21452 -1;21479 -1;21504 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04385 P006.2154;17083 P006.2155;17201 P006.2108;17355 P006.2139;17421 P006.2109;19228 P006.2156;19297 P006.2112;19763 P006.2141;19848 P006.2113;19228 P006.2157;19297 P006.2116;19763 P006.2143;19848 P006.2117;20895 P006.2158;20917 P006.2120;21043 P006.2145;21071 P006.2121;20238 P006.2159;20317 P006.2124;20504 P006.2147;20601 P006.2125;21189 P006.2160;21232 P006.2128;21302 P006.2149;21354 P006.2129;21189 P006.2161;21232 P006.2132;21302 P006.2151;21354 P006.2133;21418 P006.2162;21452 P006.2136;21479 P006.2153;21504 P006.2137"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.DegreeTransfer.Extensions.x4_255_2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (146245) 67108864, degreeTerms% "04383 1;04385 -1;17083 -1;17201 -1;17355 -1;17421 -1;19228 -2;19297 -2;19763 -2;19848 -2;20895 -1;20917 -1;21043 -1;21071 -1;20238 -1;20317 -1;20504 -1;20601 -1;21189 -2;21232 -2;21302 -2;21354 -2;21418 -1;21452 -1;21479 -1;21504 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def row8 : WeightedRow := ⟨mkRat (146245) 67108864, degreeTerms% "04383 1;04385 -1;17083 -1;17201 -1;17355 -1;17421 -1;19228 -2;19297 -2;19763 -2;19848 -2;20895 -1;20917 -1;21043 -1;21071 -1;20238 -1;20317 -1;20504 -1;20601 -1;21189 -2;21232 -2;21302 -2;21354 -2;21418 -1;21452 -1;21479 -1;21504 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04383 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-118843) 16777216, degreeTerms% "04383 1;04384 -1;17466 -1;17498 -1;17554 -1;17594 -1;20238 -3;20317 -3;20504 -3;20601 -3;21189 -3;21232 -3;21302 -3;21354 -3;21418 -1;21452 -1;21479 -1;21504 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04384 P002.0880;17466 P006.2163;17498 P006.2122;17554 P006.2146;17594 P006.2123;20238 P006.2159;20317 P006.2124;20504 P006.2147;20601 P006.2125;20238 P006.2164;20317 P006.2126;20504 P006.2148;20601 P006.2127;21189 P006.2160;21232 P006.2128;21302 P006.2149;21354 P006.2129;20238 P006.2165;20317 P006.2130;20504 P006.2150;20601 P006.2131;21189 P006.2161;21232 P006.2132;21302 P006.2151;21354 P006.2133;21189 P006.2166;21232 P006.2134;21302 P006.2152;21354 P006.2135;21418 P006.2162;21452 P006.2136;21479 P006.2153;21504 P006.2137"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.DegreeTransfer.Extensions.x4_255_5 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01766 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1039313) 67108864, degreeTerms% "01766 1;01769 -1;04393 -1;04472 -1;07897 -1;08145 -1;07904 -2;08151 -2;11287 -2;11622 -2;11293 -1;11628 -1;11852 -1;11916 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01769 P002.0769;04393 P002.0905;04472 P002.0881;07897 P002.0898;08145 P002.0883;07904 P002.0906;08151 P002.0885;11287 P002.0900;11622 P002.0887;07904 P002.0907;08151 P002.0889;11287 P002.0902;11622 P002.0891;11293 P002.0908;11628 P002.0893;11852 P002.0904;11916 P002.0895"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01766 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-997805) 67108864, degreeTerms% "01766 1;01773 -1;04381 -1;04472 -1;07877 -1;08145 -1;07890 -2;08151 -2;11273 -2;11622 -2;11279 -1;11628 -1;11845 -1;11916 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01773 P002.0769;04381 P002.0880;04472 P002.0881;07877 P002.0882;08145 P002.0883;07890 P002.0884;08151 P002.0885;11273 P002.0886;11622 P002.0887;07890 P002.0888;08151 P002.0889;11273 P002.0890;11622 P002.0891;11279 P002.0892;11628 P002.0893;11845 P002.0894;11916 P002.0895"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01766 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-824289) 67108864, degreeTerms% "01766 1;01768 -1;07483 -1;07897 -1;07877 -1;08145 -1;10981 -2;11287 -2;11273 -2;11622 -2;11780 -1;11852 -1;11845 -1;11916 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01768 P002.0769;07483 P002.0897;07877 P002.0882;07897 P002.0898;08145 P002.0883;10981 P002.0899;11273 P002.0886;11287 P002.0900;11622 P002.0887;10981 P002.0901;11273 P002.0890;11287 P002.0902;11622 P002.0891;11780 P002.0903;11845 P002.0894;11852 P002.0904;11916 P002.0895"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01766 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-641107) 67108864, degreeTerms% "01766 1;01767 -1;07490 -1;07904 -1;07890 -1;08151 -1;10981 -1;11287 -1;11273 -1;11622 -1;10987 -1;11293 -1;11279 -1;11628 -1;11780 -1;11852 -1;11845 -1;11916 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01767 P002.0909;07490 P002.0910;07890 P002.0884;07904 P002.0906;08151 P002.0885;10981 P002.0899;11273 P002.0886;11287 P002.0900;11622 P002.0887;10987 P002.0911;11279 P002.0892;11293 P002.0908;11628 P002.0893;11780 P002.0903;11845 P002.0894;11852 P002.0904;11916 P002.0895"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-641107) 67108864, degreeTerms% "01766 1;01767 -1;07490 -1;07904 -1;07890 -1;08151 -1;10981 -1;11287 -1;11273 -1;11622 -1;10987 -1;11293 -1;11279 -1;11628 -1;11780 -1;11852 -1;11845 -1;11916 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04388 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-81847) 8388608, degreeTerms% "04388 1;04393 -1;16078 -1;16120 -1;17202 -1;17422 -1;17203 -2;17423 -2;19298 -2;19850 -2;19299 -1;19851 -1;20918 -1;21073 -1;17500 -1;17597 -1;20319 -1;20604 -1;20320 -2;20605 -2;21234 -2;21357 -2;21235 -1;21358 -1;21455 -1;21508 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04393 P002.0880;16078 P006.2106;16120 P006.2107;17202 P006.2108;17422 P006.2109;17203 P006.2110;17423 P006.2111;19298 P006.2112;19850 P006.2113;17203 P006.2114;17423 P006.2115;19298 P006.2116;19850 P006.2117;19299 P006.2118;19851 P006.2119;20918 P006.2120;21073 P006.2121;17500 P006.2122;17597 P006.2123;20319 P006.2124;20604 P006.2125;20320 P006.2126;20605 P006.2127;21234 P006.2128;21357 P006.2129;20320 P006.2130;20605 P006.2131;21234 P006.2132;21357 P006.2133;21235 P006.2134;21358 P006.2135;21455 P006.2136;21508 P006.2137"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.DegreeTransfer.Extensions.x4_255_0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03152
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03168

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04388 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (188161) 33554432, degreeTerms% "04388 1;04392 -1;16098 -1;16120 -1;17356 -1;17422 -1;17358 -2;17423 -2;19765 -2;19850 -2;19766 -1;19851 -1;21045 -1;21073 -1;17555 -1;17597 -1;20507 -1;20604 -1;20508 -2;20605 -2;21305 -2;21357 -2;21306 -1;21358 -1;21483 -1;21508 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04392 P002.0880;16098 P006.2170;16120 P006.2107;17356 P006.2139;17422 P006.2109;17358 P006.2140;17423 P006.2111;19765 P006.2141;19850 P006.2113;17358 P006.2142;17423 P006.2115;19765 P006.2143;19850 P006.2117;19766 P006.2144;19851 P006.2119;21045 P006.2145;21073 P006.2121;17555 P006.2171;17597 P006.2123;20507 P006.2147;20604 P006.2125;20508 P006.2148;20605 P006.2127;21305 P006.2149;21357 P006.2129;20508 P006.2150;20605 P006.2131;21305 P006.2151;21357 P006.2133;21306 P006.2152;21358 P006.2135;21483 P006.2153;21508 P006.2137"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.DegreeTransfer.Extensions.x4_255_1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04388 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-113085) 67108864, degreeTerms% "04388 1;04391 -1;17084 -1;17202 -1;17356 -1;17422 -1;19229 -2;19298 -2;19765 -2;19850 -2;20896 -1;20918 -1;21045 -1;21073 -1;20240 -1;20319 -1;20507 -1;20604 -1;21191 -2;21234 -2;21305 -2;21357 -2;21421 -1;21455 -1;21483 -1;21508 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04391 P002.0880;17084 P006.2155;17202 P006.2108;17356 P006.2139;17422 P006.2109;19229 P006.2156;19298 P006.2112;19765 P006.2141;19850 P006.2113;19229 P006.2157;19298 P006.2116;19765 P006.2143;19850 P006.2117;20896 P006.2158;20918 P006.2120;21045 P006.2145;21073 P006.2121;20240 P006.2159;20319 P006.2124;20507 P006.2147;20604 P006.2125;21191 P006.2160;21234 P006.2128;21305 P006.2149;21357 P006.2129;21191 P006.2161;21234 P006.2132;21305 P006.2151;21357 P006.2133;21421 P006.2162;21455 P006.2136;21483 P006.2153;21508 P006.2137"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.DegreeTransfer.Extensions.x4_255_2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04388 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-66471) 67108864, degreeTerms% "04388 1;04390 -1;17085 -1;17203 -1;17358 -1;17423 -1;19229 -1;19298 -1;19765 -1;19850 -1;19230 -1;19299 -1;19766 -1;19851 -1;20896 -1;20918 -1;21045 -1;21073 -1;20241 -1;20320 -1;20508 -1;20605 -1;21191 -1;21234 -1;21305 -1;21357 -1;21192 -1;21235 -1;21306 -1;21358 -1;21421 -1;21455 -1;21483 -1;21508 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04390 P006.2167;17085 P006.2168;17203 P006.2110;17358 P006.2140;17423 P006.2111;19229 P006.2156;19298 P006.2112;19765 P006.2141;19850 P006.2113;19230 P006.2169;19299 P006.2118;19766 P006.2144;19851 P006.2119;20896 P006.2158;20918 P006.2120;21045 P006.2145;21073 P006.2121;20241 P006.2164;20320 P006.2126;20508 P006.2148;20605 P006.2127;21191 P006.2160;21234 P006.2128;21305 P006.2149;21357 P006.2129;21192 P006.2166;21235 P006.2134;21306 P006.2152;21358 P006.2135;21421 P006.2162;21455 P006.2136;21483 P006.2153;21508 P006.2137"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.DegreeTransfer.Extensions.x4_255_3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-66471) 67108864, degreeTerms% "04388 1;04390 -1;17085 -1;17203 -1;17358 -1;17423 -1;19229 -1;19298 -1;19765 -1;19850 -1;19230 -1;19299 -1;19766 -1;19851 -1;20896 -1;20918 -1;21045 -1;21073 -1;20241 -1;20320 -1;20508 -1;20605 -1;21191 -1;21234 -1;21305 -1;21357 -1;21192 -1;21235 -1;21306 -1;21358 -1;21421 -1;21455 -1;21483 -1;21508 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04388 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1189807) 67108864, degreeTerms% "04388 1;04389 -1;17468 -1;17500 -1;17555 -1;17597 -1;20240 -1;20319 -1;20507 -1;20604 -1;20241 -2;20320 -2;20508 -2;20605 -2;21191 -2;21234 -2;21305 -2;21357 -2;21192 -1;21235 -1;21306 -1;21358 -1;21421 -1;21455 -1;21483 -1;21508 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04389 P002.0880;17468 P006.2163;17500 P006.2122;17555 P006.2171;17597 P006.2123;20240 P006.2159;20319 P006.2124;20507 P006.2147;20604 P006.2125;20241 P006.2164;20320 P006.2126;20508 P006.2148;20605 P006.2127;21191 P006.2160;21234 P006.2128;21305 P006.2149;21357 P006.2129;20241 P006.2165;20320 P006.2130;20508 P006.2150;20605 P006.2131;21191 P006.2161;21234 P006.2132;21305 P006.2151;21357 P006.2133;21192 P006.2166;21235 P006.2134;21306 P006.2152;21358 P006.2135;21421 P006.2162;21455 P006.2136;21483 P006.2153;21508 P006.2137"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.DegreeTransfer.Extensions.x4_255_5 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01786 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-624277) 67108864, degreeTerms% "01786 1;01790 -1;04399 -1;04478 -1;07916 -1;08162 -1;07987 -2;08202 -2;11346 -2;11686 -2;11400 -1;11737 -1;11863 -1;11927 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01790 P002.0769;04399 P002.0880;04478 P002.0881;07916 P002.0882;08162 P002.0883;07987 P002.0884;08202 P002.0885;11346 P002.0886;11686 P002.0887;07987 P002.0888;08202 P002.0889;11346 P002.0890;11686 P002.0891;11400 P002.0892;11737 P002.0893;11863 P002.0894;11927 P002.0895"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01786 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-72315) 16777216, degreeTerms% "01786 1;01789 -1;04440 -1;04478 -1;08026 -1;08162 -1;08046 -2;08202 -2;11426 -2;11686 -2;11459 -1;11737 -1;11886 -1;11927 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01789 P002.0769;04440 P002.0905;04478 P002.0881;08026 P002.0898;08162 P002.0883;08046 P002.0906;08202 P002.0885;11426 P002.0900;11686 P002.0887;08046 P002.0907;08202 P002.0889;11426 P002.0902;11686 P002.0891;11459 P002.0908;11737 P002.0893;11886 P002.0904;11927 P002.0895"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01786 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (545597) 67108864, degreeTerms% "01786 1;01788 -1;07502 -1;07916 -1;08026 -1;08162 -1;11001 -2;11346 -2;11426 -2;11686 -2;11792 -1;11863 -1;11886 -1;11927 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01788 P002.0769;07502 P002.0897;07916 P002.0882;08026 P002.0898;08162 P002.0883;11001 P002.0899;11346 P002.0886;11426 P002.0900;11686 P002.0887;11001 P002.0901;11346 P002.0890;11426 P002.0902;11686 P002.0891;11792 P002.0903;11863 P002.0894;11886 P002.0904;11927 P002.0895"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01786 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (154991) 33554432, degreeTerms% "01786 1;01787 -1;07534 -1;07987 -1;08046 -1;08202 -1;11001 -1;11346 -1;11426 -1;11686 -1;11052 -1;11400 -1;11459 -1;11737 -1;11792 -1;11863 -1;11886 -1;11927 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01787 P002.0909;07534 P002.0910;07987 P002.0884;08046 P002.0906;08202 P002.0885;11001 P002.0899;11346 P002.0886;11426 P002.0900;11686 P002.0887;11052 P002.0911;11400 P002.0892;11459 P002.0908;11737 P002.0893;11792 P002.0903;11863 P002.0894;11886 P002.0904;11927 P002.0895"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (154991) 33554432, degreeTerms% "01786 1;01787 -1;07534 -1;07987 -1;08046 -1;08202 -1;11001 -1;11346 -1;11426 -1;11686 -1;11052 -1;11400 -1;11459 -1;11737 -1;11792 -1;11863 -1;11886 -1;11927 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04394 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1595145) 33554432, degreeTerms% "04394 1;04399 -1;16079 -1;16121 -1;17205 -1;17425 -1;17218 -2;17433 -2;19308 -2;19861 -2;19317 -1;19871 -1;20920 -1;21075 -1;17507 -1;17610 -1;20331 -1;20617 -1;20344 -2;20632 -2;21238 -2;21361 -2;21244 -1;21368 -1;21456 -1;21509 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04399 P002.0880;16079 P006.2106;16121 P006.2107;17205 P006.2108;17425 P006.2109;17218 P006.2110;17433 P006.2111;19308 P006.2112;19861 P006.2113;17218 P006.2114;17433 P006.2115;19308 P006.2116;19861 P006.2117;19317 P006.2118;19871 P006.2119;20920 P006.2120;21075 P006.2121;17507 P006.2122;17610 P006.2123;20331 P006.2124;20617 P006.2125;20344 P006.2126;20632 P006.2127;21238 P006.2128;21361 P006.2129;20344 P006.2130;20632 P006.2131;21238 P006.2132;21361 P006.2133;21244 P006.2172;21368 P006.2173;21456 P006.2136;21509 P006.2137"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.DegreeTransfer.Extensions.x4_255_0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04394 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2669325) 67108864, degreeTerms% "04394 1;04398 -1;16100 -1;16121 -1;17360 -1;17425 -1;17367 -2;17433 -2;19768 -2;19861 -2;19778 -1;19871 -1;21047 -1;21075 -1;17562 -1;17610 -1;20511 -1;20617 -1;20526 -2;20632 -2;21309 -2;21361 -2;21327 -1;21368 -1;21484 -1;21509 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04398 P002.0880;16100 P006.2138;16121 P006.2107;17360 P006.2139;17425 P006.2109;17367 P006.2140;17433 P006.2111;19768 P006.2141;19861 P006.2113;17367 P006.2142;17433 P006.2115;19768 P006.2143;19861 P006.2117;19778 P006.2144;19871 P006.2119;21047 P006.2145;21075 P006.2121;17562 P006.2146;17610 P006.2123;20511 P006.2147;20617 P006.2125;20526 P006.2148;20632 P006.2127;21309 P006.2149;21361 P006.2129;20526 P006.2150;20632 P006.2131;21309 P006.2151;21361 P006.2133;21327 P006.2152;21368 P006.2173;21484 P006.2153;21509 P006.2137"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.DegreeTransfer.Extensions.x4_255_1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04394 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (106317) 8388608, degreeTerms% "04394 1;04397 -1;17087 -1;17205 -1;17360 -1;17425 -1;19232 -2;19308 -2;19768 -2;19861 -2;20898 -1;20920 -1;21047 -1;21075 -1;20244 -1;20331 -1;20511 -1;20617 -1;21195 -2;21238 -2;21309 -2;21361 -2;21422 -1;21456 -1;21484 -1;21509 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04397 P002.0880;17087 P006.2155;17205 P006.2108;17360 P006.2139;17425 P006.2109;19232 P006.2156;19308 P006.2112;19768 P006.2141;19861 P006.2113;19232 P006.2157;19308 P006.2116;19768 P006.2143;19861 P006.2117;20898 P006.2158;20920 P006.2120;21047 P006.2145;21075 P006.2121;20244 P006.2159;20331 P006.2124;20511 P006.2147;20617 P006.2125;21195 P006.2160;21238 P006.2128;21309 P006.2149;21361 P006.2129;21195 P006.2161;21238 P006.2132;21309 P006.2151;21361 P006.2133;21422 P006.2162;21456 P006.2136;21484 P006.2153;21509 P006.2137"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.DegreeTransfer.Extensions.x4_255_2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04394 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-589) 2097152, degreeTerms% "04394 1;04396 -1;17093 -1;17218 -1;17367 -1;17433 -1;19232 -1;19308 -1;19768 -1;19861 -1;19241 -1;19317 -1;19778 -1;19871 -1;20898 -1;20920 -1;21047 -1;21075 -1;20257 -1;20344 -1;20526 -1;20632 -1;21195 -1;21238 -1;21309 -1;21361 -1;21211 -1;21244 -1;21327 -1;21368 -1;21422 -1;21456 -1;21484 -1;21509 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04396 P006.2167;17093 P006.2168;17218 P006.2110;17367 P006.2140;17433 P006.2111;19232 P006.2156;19308 P006.2112;19768 P006.2141;19861 P006.2113;19241 P006.2169;19317 P006.2118;19778 P006.2144;19871 P006.2119;20898 P006.2158;20920 P006.2120;21047 P006.2145;21075 P006.2121;20257 P006.2164;20344 P006.2126;20526 P006.2148;20632 P006.2127;21195 P006.2160;21238 P006.2128;21309 P006.2149;21361 P006.2129;21211 P006.2166;21244 P006.2172;21327 P006.2152;21368 P006.2173;21422 P006.2162;21456 P006.2136;21484 P006.2153;21509 P006.2137"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.DegreeTransfer.Extensions.x4_255_3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-589) 2097152, degreeTerms% "04394 1;04396 -1;17093 -1;17218 -1;17367 -1;17433 -1;19232 -1;19308 -1;19768 -1;19861 -1;19241 -1;19317 -1;19778 -1;19871 -1;20898 -1;20920 -1;21047 -1;21075 -1;20257 -1;20344 -1;20526 -1;20632 -1;21195 -1;21238 -1;21309 -1;21361 -1;21211 -1;21244 -1;21327 -1;21368 -1;21422 -1;21456 -1;21484 -1;21509 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04394 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-22377) 33554432, degreeTerms% "04394 1;04395 -1;17474 -1;17507 -1;17562 -1;17610 -1;20244 -1;20331 -1;20511 -1;20617 -1;20257 -2;20344 -2;20526 -2;20632 -2;21195 -2;21238 -2;21309 -2;21361 -2;21211 -1;21244 -1;21327 -1;21368 -1;21422 -1;21456 -1;21484 -1;21509 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04395 P002.0880;17474 P006.2163;17507 P006.2122;17562 P006.2146;17610 P006.2123;20244 P006.2159;20331 P006.2124;20511 P006.2147;20617 P006.2125;20257 P006.2164;20344 P006.2126;20526 P006.2148;20632 P006.2127;21195 P006.2160;21238 P006.2128;21309 P006.2149;21361 P006.2129;20257 P006.2165;20344 P006.2130;20526 P006.2150;20632 P006.2131;21195 P006.2161;21238 P006.2132;21309 P006.2151;21361 P006.2133;21211 P006.2166;21244 P006.2172;21327 P006.2152;21368 P006.2173;21422 P006.2162;21456 P006.2136;21484 P006.2153;21509 P006.2137"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.DegreeTransfer.Extensions.x4_255_5 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 5 row15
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

end EN.Certificate.ReplayDegreeRows.Rows03168
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03184

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01802 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (57103) 8388608, degreeTerms% "01802 1;01806 -1;04405 -1;04483 -1;07929 -2;08174 -2;11352 -1;11692 -1;07993 -1;08207 -1;11359 -2;11699 -2;11868 -1;11932 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01806 P002.0769;04405 P002.0880;04483 P002.0881;07929 P002.0882;08174 P002.0883;07929 P002.0884;08174 P002.0885;11352 P002.0886;11692 P002.0887;07993 P002.0888;08207 P002.0889;11359 P002.0890;11699 P002.0891;11359 P002.0892;11699 P002.0893;11868 P002.0894;11932 P002.0895"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01802 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (333217) 33554432, degreeTerms% "01802 1;01805 -1;04446 -1;04483 -1;08033 -2;08174 -2;11432 -1;11692 -1;08052 -1;08207 -1;11439 -2;11699 -2;11892 -1;11932 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01805 P002.0769;04446 P002.0905;04483 P002.0881;08033 P002.0898;08174 P002.0883;08033 P002.0906;08174 P002.0885;11432 P002.0900;11692 P002.0887;08052 P002.0907;08207 P002.0889;11439 P002.0902;11699 P002.0891;11439 P002.0908;11699 P002.0893;11892 P002.0904;11932 P002.0895"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01802 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (516767) 33554432, degreeTerms% "01802 1;01804 -1;07509 -1;07929 -1;08033 -1;08174 -1;11007 -1;11352 -1;11432 -1;11692 -1;11014 -1;11359 -1;11439 -1;11699 -1;11798 -1;11868 -1;11892 -1;11932 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01804 P002.0912;07509 P002.0897;07929 P002.0882;08033 P002.0898;08174 P002.0883;11007 P002.0899;11352 P002.0886;11432 P002.0900;11692 P002.0887;11014 P002.0901;11359 P002.0890;11439 P002.0902;11699 P002.0891;11798 P002.0903;11868 P002.0894;11892 P002.0904;11932 P002.0895"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (516767) 33554432, degreeTerms% "01802 1;01804 -1;07509 -1;07929 -1;08033 -1;08174 -1;11007 -1;11352 -1;11432 -1;11692 -1;11014 -1;11359 -1;11439 -1;11699 -1;11798 -1;11868 -1;11892 -1;11932 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01802 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-184949) 33554432, degreeTerms% "01802 1;01803 -1;07540 -1;07993 -1;08052 -1;08207 -1;11014 -2;11359 -2;11439 -2;11699 -2;11798 -1;11868 -1;11892 -1;11932 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01803 P002.0769;07540 P002.0913;07993 P002.0888;08052 P002.0907;08207 P002.0889;11014 P002.0901;11359 P002.0890;11439 P002.0902;11699 P002.0891;11014 P002.0911;11359 P002.0892;11439 P002.0908;11699 P002.0893;11798 P002.0903;11868 P002.0894;11892 P002.0904;11932 P002.0895"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04400 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1277089) 67108864, degreeTerms% "04400 1;04405 -1;16080 -1;16122 -1;17207 -2;17427 -2;19309 -1;19862 -1;17219 -1;17434 -1;19310 -2;19863 -2;20921 -1;21076 -1;17508 -1;17611 -1;20333 -2;20619 -2;21239 -1;21362 -1;20345 -1;20633 -1;21240 -2;21363 -2;21457 -1;21510 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04405 P002.0880;16080 P006.2106;16122 P006.2107;17207 P006.2108;17427 P006.2109;17207 P006.2110;17427 P006.2111;19309 P006.2112;19862 P006.2113;17219 P006.2114;17434 P006.2115;19310 P006.2116;19863 P006.2117;19310 P006.2118;19863 P006.2119;20921 P006.2120;21076 P006.2121;17508 P006.2122;17611 P006.2123;20333 P006.2124;20619 P006.2125;20333 P006.2126;20619 P006.2127;21239 P006.2128;21362 P006.2129;20345 P006.2130;20633 P006.2131;21240 P006.2174;21363 P006.2175;21240 P006.2172;21363 P006.2173;21457 P006.2136;21510 P006.2137"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.DegreeTransfer.Extensions.x4_255_0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04400 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-334831) 8388608, degreeTerms% "04400 1;04404 -1;16101 -1;16122 -1;17361 -2;17427 -2;19769 -1;19862 -1;17368 -1;17434 -1;19770 -2;19863 -2;21048 -1;21076 -1;17563 -1;17611 -1;20513 -2;20619 -2;21310 -1;21362 -1;20527 -1;20633 -1;21312 -2;21363 -2;21485 -1;21510 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04404 P002.0880;16101 P006.2138;16122 P006.2107;17361 P006.2139;17427 P006.2109;17361 P006.2140;17427 P006.2111;19769 P006.2141;19862 P006.2113;17368 P006.2142;17434 P006.2115;19770 P006.2143;19863 P006.2117;19770 P006.2144;19863 P006.2119;21048 P006.2145;21076 P006.2121;17563 P006.2146;17611 P006.2123;20513 P006.2147;20619 P006.2125;20513 P006.2148;20619 P006.2127;21310 P006.2149;21362 P006.2129;20527 P006.2150;20633 P006.2131;21312 P006.2151;21363 P006.2175;21312 P006.2152;21363 P006.2173;21485 P006.2153;21510 P006.2137"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.DegreeTransfer.Extensions.x4_255_1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04400 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-253825) 67108864, degreeTerms% "04400 1;04403 -1;17088 -1;17207 -1;17361 -1;17427 -1;19233 -1;19309 -1;19769 -1;19862 -1;19234 -1;19310 -1;19770 -1;19863 -1;20899 -1;20921 -1;21048 -1;21076 -1;20246 -1;20333 -1;20513 -1;20619 -1;21196 -1;21239 -1;21310 -1;21362 -1;21198 -1;21240 -1;21312 -1;21363 -1;21423 -1;21457 -1;21485 -1;21510 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04403 P006.2176;17088 P006.2155;17207 P006.2108;17361 P006.2139;17427 P006.2109;19233 P006.2156;19309 P006.2112;19769 P006.2141;19862 P006.2113;19234 P006.2157;19310 P006.2116;19770 P006.2143;19863 P006.2117;20899 P006.2158;20921 P006.2120;21048 P006.2145;21076 P006.2121;20246 P006.2159;20333 P006.2124;20513 P006.2147;20619 P006.2125;21196 P006.2160;21239 P006.2128;21310 P006.2149;21362 P006.2129;21198 P006.2161;21240 P006.2174;21312 P006.2151;21363 P006.2175;21423 P006.2162;21457 P006.2136;21485 P006.2153;21510 P006.2137"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.DegreeTransfer.Extensions.x4_255_2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-253825) 67108864, degreeTerms% "04400 1;04403 -1;17088 -1;17207 -1;17361 -1;17427 -1;19233 -1;19309 -1;19769 -1;19862 -1;19234 -1;19310 -1;19770 -1;19863 -1;20899 -1;20921 -1;21048 -1;21076 -1;20246 -1;20333 -1;20513 -1;20619 -1;21196 -1;21239 -1;21310 -1;21362 -1;21198 -1;21240 -1;21312 -1;21363 -1;21423 -1;21457 -1;21485 -1;21510 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04400 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (23777) 4194304, degreeTerms% "04400 1;04402 -1;17094 -1;17219 -1;17368 -1;17434 -1;19234 -2;19310 -2;19770 -2;19863 -2;20899 -1;20921 -1;21048 -1;21076 -1;20258 -1;20345 -1;20527 -1;20633 -1;21198 -2;21240 -2;21312 -2;21363 -2;21423 -1;21457 -1;21485 -1;21510 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04402 P002.0880;17094 P006.2177;17219 P006.2114;17368 P006.2142;17434 P006.2115;19234 P006.2157;19310 P006.2116;19770 P006.2143;19863 P006.2117;19234 P006.2169;19310 P006.2118;19770 P006.2144;19863 P006.2119;20899 P006.2158;20921 P006.2120;21048 P006.2145;21076 P006.2121;20258 P006.2165;20345 P006.2130;20527 P006.2150;20633 P006.2131;21198 P006.2161;21240 P006.2174;21312 P006.2151;21363 P006.2175;21198 P006.2166;21240 P006.2172;21312 P006.2152;21363 P006.2173;21423 P006.2162;21457 P006.2136;21485 P006.2153;21510 P006.2137"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.DegreeTransfer.Extensions.x4_255_4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04400 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (595089) 67108864, degreeTerms% "04400 1;04401 -1;17475 -1;17508 -1;17563 -1;17611 -1;20246 -2;20333 -2;20513 -2;20619 -2;21196 -1;21239 -1;21310 -1;21362 -1;20258 -1;20345 -1;20527 -1;20633 -1;21198 -2;21240 -2;21312 -2;21363 -2;21423 -1;21457 -1;21485 -1;21510 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04401 P002.0880;17475 P006.2163;17508 P006.2122;17563 P006.2146;17611 P006.2123;20246 P006.2159;20333 P006.2124;20513 P006.2147;20619 P006.2125;20246 P006.2164;20333 P006.2126;20513 P006.2148;20619 P006.2127;21196 P006.2160;21239 P006.2128;21310 P006.2149;21362 P006.2129;20258 P006.2165;20345 P006.2130;20527 P006.2150;20633 P006.2131;21198 P006.2161;21240 P006.2174;21312 P006.2151;21363 P006.2175;21198 P006.2166;21240 P006.2172;21312 P006.2152;21363 P006.2173;21423 P006.2162;21457 P006.2136;21485 P006.2153;21510 P006.2137"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.DegreeTransfer.Extensions.x4_255_5 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04406 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-949269) 33554432, degreeTerms% "04406 1;04411 -1;16081 -1;16123 -1;17208 -1;17428 -1;17220 -2;17435 -2;19311 -2;19864 -2;19318 -1;19872 -1;20922 -1;21077 -1;17504 -1;17606 -1;20332 -1;20618 -1;20339 -2;20626 -2;21240 -2;21363 -2;21245 -1;21369 -1;21458 -1;21511 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04411 P002.0880;16081 P006.2106;16123 P006.2107;17208 P006.2108;17428 P006.2109;17220 P006.2110;17435 P006.2111;19311 P006.2112;19864 P006.2113;17220 P006.2114;17435 P006.2115;19311 P006.2116;19864 P006.2117;19318 P006.2118;19872 P006.2119;20922 P006.2120;21077 P006.2121;17504 P006.2122;17606 P006.2123;20332 P006.2124;20618 P006.2125;20339 P006.2126;20626 P006.2127;21240 P006.2128;21363 P006.2129;20339 P006.2130;20626 P006.2131;21240 P006.2132;21363 P006.2133;21245 P006.2134;21369 P006.2135;21458 P006.2136;21511 P006.2137"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.DegreeTransfer.Extensions.x4_255_0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04406 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-3375861) 67108864, degreeTerms% "04406 1;04410 -1;16102 -1;16123 -1;17362 -1;17428 -1;17369 -2;17435 -2;19771 -2;19864 -2;19779 -1;19872 -1;21049 -1;21077 -1;17558 -1;17606 -1;20512 -1;20618 -1;20520 -2;20626 -2;21311 -2;21363 -2;21321 -1;21369 -1;21486 -1;21511 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04410 P002.0880;16102 P006.2138;16123 P006.2107;17362 P006.2139;17428 P006.2109;17369 P006.2140;17435 P006.2111;19771 P006.2141;19864 P006.2113;17369 P006.2142;17435 P006.2115;19771 P006.2143;19864 P006.2117;19779 P006.2144;19872 P006.2119;21049 P006.2145;21077 P006.2121;17558 P006.2146;17606 P006.2123;20512 P006.2147;20618 P006.2125;20520 P006.2148;20626 P006.2127;21311 P006.2149;21363 P006.2129;20520 P006.2150;20626 P006.2131;21311 P006.2151;21363 P006.2133;21321 P006.2152;21369 P006.2135;21486 P006.2153;21511 P006.2137"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.DegreeTransfer.Extensions.x4_255_1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04406 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-62341) 33554432, degreeTerms% "04406 1;04409 -1;17089 -1;17208 -1;17362 -1;17428 -1;19235 -2;19311 -2;19771 -2;19864 -2;20900 -1;20922 -1;21049 -1;21077 -1;20245 -1;20332 -1;20512 -1;20618 -1;21197 -2;21240 -2;21311 -2;21363 -2;21424 -1;21458 -1;21486 -1;21511 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04409 P002.0880;17089 P006.2155;17208 P006.2108;17362 P006.2139;17428 P006.2109;19235 P006.2156;19311 P006.2112;19771 P006.2141;19864 P006.2113;19235 P006.2157;19311 P006.2116;19771 P006.2143;19864 P006.2117;20900 P006.2158;20922 P006.2120;21049 P006.2145;21077 P006.2121;20245 P006.2159;20332 P006.2124;20512 P006.2147;20618 P006.2125;21197 P006.2160;21240 P006.2128;21311 P006.2149;21363 P006.2129;21197 P006.2161;21240 P006.2132;21311 P006.2151;21363 P006.2133;21424 P006.2162;21458 P006.2136;21486 P006.2153;21511 P006.2137"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.DegreeTransfer.Extensions.x4_255_2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04406 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-409523) 33554432, degreeTerms% "04406 1;04408 -1;17095 -1;17220 -1;17369 -1;17435 -1;19235 -1;19311 -1;19771 -1;19864 -1;19242 -1;19318 -1;19779 -1;19872 -1;20900 -1;20922 -1;21049 -1;21077 -1;20252 -1;20339 -1;20520 -1;20626 -1;21197 -1;21240 -1;21311 -1;21363 -1;21206 -1;21245 -1;21321 -1;21369 -1;21424 -1;21458 -1;21486 -1;21511 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04408 P006.2167;17095 P006.2168;17220 P006.2110;17369 P006.2140;17435 P006.2111;19235 P006.2156;19311 P006.2112;19771 P006.2141;19864 P006.2113;19242 P006.2169;19318 P006.2118;19779 P006.2144;19872 P006.2119;20900 P006.2158;20922 P006.2120;21049 P006.2145;21077 P006.2121;20252 P006.2164;20339 P006.2126;20520 P006.2148;20626 P006.2127;21197 P006.2160;21240 P006.2128;21311 P006.2149;21363 P006.2129;21206 P006.2166;21245 P006.2134;21321 P006.2152;21369 P006.2135;21424 P006.2162;21458 P006.2136;21486 P006.2153;21511 P006.2137"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.DegreeTransfer.Extensions.x4_255_3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-409523) 33554432, degreeTerms% "04406 1;04408 -1;17095 -1;17220 -1;17369 -1;17435 -1;19235 -1;19311 -1;19771 -1;19864 -1;19242 -1;19318 -1;19779 -1;19872 -1;20900 -1;20922 -1;21049 -1;21077 -1;20252 -1;20339 -1;20520 -1;20626 -1;21197 -1;21240 -1;21311 -1;21363 -1;21206 -1;21245 -1;21321 -1;21369 -1;21424 -1;21458 -1;21486 -1;21511 -1"⟩

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  rowOK14 H w D hD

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

end EN.Certificate.ReplayDegreeRows.Rows03184
end
