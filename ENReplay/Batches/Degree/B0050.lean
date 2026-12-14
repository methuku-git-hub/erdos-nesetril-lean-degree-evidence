module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127
public import ENReplay.DegreeTransfer.Extensions
public import ENReplay.DegreeTransfer.More
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.P006
public import ENReplay.DegreeTransfer.R000
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayMaskMoves
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayPreparedTargets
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
namespace EN.Certificate.ReplayDegreeRows.Rows03200

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04406 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-163723) 33554432, degreeTerms% "04406 1;04407 -1;17471 -1;17504 -1;17558 -1;17606 -1;20245 -1;20332 -1;20512 -1;20618 -1;20252 -2;20339 -2;20520 -2;20626 -2;21197 -2;21240 -2;21311 -2;21363 -2;21206 -1;21245 -1;21321 -1;21369 -1;21424 -1;21458 -1;21486 -1;21511 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04407 P002.0880;17471 P006.2163;17504 P006.2122;17558 P006.2146;17606 P006.2123;20245 P006.2159;20332 P006.2124;20512 P006.2147;20618 P006.2125;20252 P006.2164;20339 P006.2126;20520 P006.2148;20626 P006.2127;21197 P006.2160;21240 P006.2128;21311 P006.2149;21363 P006.2129;20252 P006.2165;20339 P006.2130;20520 P006.2150;20626 P006.2131;21197 P006.2161;21240 P006.2132;21311 P006.2151;21363 P006.2133;21206 P006.2166;21245 P006.2134;21321 P006.2152;21369 P006.2135;21424 P006.2162;21458 P006.2136;21486 P006.2153;21511 P006.2137"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.DegreeTransfer.Extensions.x4_255_5 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01814 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-868909) 67108864, degreeTerms% "01814 1;01817 -1;04417 -1;04487 -1;07935 -1;08179 -1;08007 -2;08212 -2;11366 -2;11705 -2;11413 -1;11742 -1;11874 -1;11937 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01817 P002.0769;04417 P002.0905;04487 P002.0881;07935 P002.0898;08179 P002.0883;08007 P002.0906;08212 P002.0885;11366 P002.0900;11705 P002.0887;08007 P002.0907;08212 P002.0889;11366 P002.0902;11705 P002.0891;11413 P002.0908;11742 P002.0893;11874 P002.0904;11937 P002.0895"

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
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01814 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-659355) 16777216, degreeTerms% "01814 1;01818 -1;04416 -1;04487 -1;07934 -1;08179 -1;08006 -2;08212 -2;11365 -2;11705 -2;11412 -1;11742 -1;11873 -1;11937 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01818 P002.0769;04416 P002.0880;04487 P002.0881;07934 P002.0882;08179 P002.0883;08006 P002.0884;08212 P002.0885;11365 P002.0886;11705 P002.0887;08006 P002.0888;08212 P002.0889;11365 P002.0890;11705 P002.0891;11412 P002.0892;11742 P002.0893;11873 P002.0894;11937 P002.0895"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01814 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-111349) 8388608, degreeTerms% "01814 1;01816 -1;07514 -1;07935 -1;07934 -1;08179 -1;11020 -2;11366 -2;11365 -2;11705 -2;11803 -1;11874 -1;11873 -1;11937 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01816 P002.0769;07514 P002.0897;07934 P002.0882;07935 P002.0898;08179 P002.0883;11020 P002.0899;11365 P002.0886;11366 P002.0900;11705 P002.0887;11020 P002.0901;11365 P002.0890;11366 P002.0902;11705 P002.0891;11803 P002.0903;11873 P002.0894;11874 P002.0904;11937 P002.0895"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01814 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-135363) 8388608, degreeTerms% "01814 1;01815 -1;07546 -1;08007 -1;08006 -1;08212 -1;11020 -1;11366 -1;11365 -1;11705 -1;11057 -1;11413 -1;11412 -1;11742 -1;11803 -1;11874 -1;11873 -1;11937 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01815 P002.0909;07546 P002.0910;08006 P002.0884;08007 P002.0906;08212 P002.0885;11020 P002.0899;11365 P002.0886;11366 P002.0900;11705 P002.0887;11057 P002.0911;11412 P002.0892;11413 P002.0908;11742 P002.0893;11803 P002.0903;11873 P002.0894;11874 P002.0904;11937 P002.0895"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-135363) 8388608, degreeTerms% "01814 1;01815 -1;07546 -1;08007 -1;08006 -1;08212 -1;11020 -1;11366 -1;11365 -1;11705 -1;11057 -1;11413 -1;11412 -1;11742 -1;11803 -1;11874 -1;11873 -1;11937 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04412 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (455089) 67108864, degreeTerms% "04412 1;04417 -1;16082 -1;16124 -1;17209 -1;17429 -1;17222 -2;17437 -2;19312 -2;19866 -2;19320 -1;19875 -1;20923 -1;21079 -1;17509 -1;17613 -1;20334 -1;20621 -1;20347 -2;20636 -2;21241 -2;21365 -2;21249 -1;21374 -1;21462 -1;21515 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04417 P002.0880;16082 P006.2106;16124 P006.2107;17209 P006.2108;17429 P006.2109;17222 P006.2110;17437 P006.2111;19312 P006.2112;19866 P006.2113;17222 P006.2114;17437 P006.2115;19312 P006.2116;19866 P006.2117;19320 P006.2118;19875 P006.2119;20923 P006.2120;21079 P006.2121;17509 P006.2122;17613 P006.2123;20334 P006.2124;20621 P006.2125;20347 P006.2126;20636 P006.2127;21241 P006.2128;21365 P006.2129;20347 P006.2130;20636 P006.2131;21241 P006.2132;21365 P006.2133;21249 P006.2172;21374 P006.2173;21462 P006.2136;21515 P006.2137"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.DegreeTransfer.Extensions.x4_255_0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04412 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1112327) 67108864, degreeTerms% "04412 1;04416 -1;16103 -1;16124 -1;17363 -1;17429 -1;17372 -2;17437 -2;19773 -2;19866 -2;19782 -1;19875 -1;21051 -1;21079 -1;17564 -1;17613 -1;20515 -1;20621 -1;20530 -2;20636 -2;21314 -2;21365 -2;21330 -1;21374 -1;21490 -1;21515 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04416 P002.0880;16103 P006.2138;16124 P006.2107;17363 P006.2139;17429 P006.2109;17372 P006.2140;17437 P006.2111;19773 P006.2141;19866 P006.2113;17372 P006.2142;17437 P006.2115;19773 P006.2143;19866 P006.2117;19782 P006.2144;19875 P006.2119;21051 P006.2145;21079 P006.2121;17564 P006.2146;17613 P006.2123;20515 P006.2147;20621 P006.2125;20530 P006.2148;20636 P006.2127;21314 P006.2149;21365 P006.2129;20530 P006.2150;20636 P006.2131;21314 P006.2151;21365 P006.2133;21330 P006.2152;21374 P006.2173;21490 P006.2153;21515 P006.2137"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.DegreeTransfer.Extensions.x4_255_1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04412 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-927251) 67108864, degreeTerms% "04412 1;04415 -1;17090 -1;17209 -1;17363 -1;17429 -1;19236 -2;19312 -2;19773 -2;19866 -2;20901 -1;20923 -1;21051 -1;21079 -1;20247 -1;20334 -1;20515 -1;20621 -1;21199 -2;21241 -2;21314 -2;21365 -2;21428 -1;21462 -1;21490 -1;21515 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04415 P002.0880;17090 P006.2155;17209 P006.2108;17363 P006.2139;17429 P006.2109;19236 P006.2156;19312 P006.2112;19773 P006.2141;19866 P006.2113;19236 P006.2157;19312 P006.2116;19773 P006.2143;19866 P006.2117;20901 P006.2158;20923 P006.2120;21051 P006.2145;21079 P006.2121;20247 P006.2159;20334 P006.2124;20515 P006.2147;20621 P006.2125;21199 P006.2160;21241 P006.2128;21314 P006.2149;21365 P006.2129;21199 P006.2161;21241 P006.2132;21314 P006.2151;21365 P006.2133;21428 P006.2162;21462 P006.2136;21490 P006.2153;21515 P006.2137"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.DegreeTransfer.Extensions.x4_255_2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04412 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-270115) 16777216, degreeTerms% "04412 1;04414 -1;17097 -1;17222 -1;17372 -1;17437 -1;19236 -1;19312 -1;19773 -1;19866 -1;19244 -1;19320 -1;19782 -1;19875 -1;20901 -1;20923 -1;21051 -1;21079 -1;20260 -1;20347 -1;20530 -1;20636 -1;21199 -1;21241 -1;21314 -1;21365 -1;21213 -1;21249 -1;21330 -1;21374 -1;21428 -1;21462 -1;21490 -1;21515 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04414 P006.2167;17097 P006.2168;17222 P006.2110;17372 P006.2140;17437 P006.2111;19236 P006.2156;19312 P006.2112;19773 P006.2141;19866 P006.2113;19244 P006.2169;19320 P006.2118;19782 P006.2144;19875 P006.2119;20901 P006.2158;20923 P006.2120;21051 P006.2145;21079 P006.2121;20260 P006.2164;20347 P006.2126;20530 P006.2148;20636 P006.2127;21199 P006.2160;21241 P006.2128;21314 P006.2149;21365 P006.2129;21213 P006.2166;21249 P006.2172;21330 P006.2152;21374 P006.2173;21428 P006.2162;21462 P006.2136;21490 P006.2153;21515 P006.2137"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.DegreeTransfer.Extensions.x4_255_3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-270115) 16777216, degreeTerms% "04412 1;04414 -1;17097 -1;17222 -1;17372 -1;17437 -1;19236 -1;19312 -1;19773 -1;19866 -1;19244 -1;19320 -1;19782 -1;19875 -1;20901 -1;20923 -1;21051 -1;21079 -1;20260 -1;20347 -1;20530 -1;20636 -1;21199 -1;21241 -1;21314 -1;21365 -1;21213 -1;21249 -1;21330 -1;21374 -1;21428 -1;21462 -1;21490 -1;21515 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04412 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (846433) 33554432, degreeTerms% "04412 1;04413 -1;17476 -1;17509 -1;17564 -1;17613 -1;20247 -1;20334 -1;20515 -1;20621 -1;20260 -2;20347 -2;20530 -2;20636 -2;21199 -2;21241 -2;21314 -2;21365 -2;21213 -1;21249 -1;21330 -1;21374 -1;21428 -1;21462 -1;21490 -1;21515 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04413 P002.0880;17476 P006.2163;17509 P006.2122;17564 P006.2146;17613 P006.2123;20247 P006.2159;20334 P006.2124;20515 P006.2147;20621 P006.2125;20260 P006.2164;20347 P006.2126;20530 P006.2148;20636 P006.2127;21199 P006.2160;21241 P006.2128;21314 P006.2149;21365 P006.2129;20260 P006.2165;20347 P006.2130;20530 P006.2150;20636 P006.2131;21199 P006.2161;21241 P006.2132;21314 P006.2151;21365 P006.2133;21213 P006.2166;21249 P006.2172;21330 P006.2152;21374 P006.2173;21428 P006.2162;21462 P006.2136;21490 P006.2153;21515 P006.2137"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.DegreeTransfer.Extensions.x4_255_5 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01826 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1940821) 67108864, degreeTerms% "01826 1;01830 -1;04424 -1;04491 -1;07942 -1;08190 -1;08000 -1;08189 -1;11373 -1;11710 -1;08014 -1;08216 -1;11380 -1;11717 -1;11407 -1;11716 -1;11881 -1;11942 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01830 P002.0769;04424 R000.0003;04491 P002.0881;08000 P002.0898;08189 P002.0883;07942 P002.0906;08190 P002.0915;11373 P002.0917;11710 P002.0887;08014 P002.0919;08216 P002.0889;11407 P002.0902;11716 P002.0891;11380 P002.0908;11717 P002.0916;11881 P002.0918;11942 P002.0895"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01826 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (41041) 33554432, degreeTerms% "01826 1;01831 -1;04423 -1;04491 -1;07999 -1;08190 -1;07941 -1;08189 -1;11372 -1;11710 -1;08013 -1;08216 -1;11406 -1;11717 -1;11379 -1;11716 -1;11880 -1;11942 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01831 P002.0769;04423 P002.0880;04491 P002.0881;07941 P002.0882;08189 P002.0883;07999 P002.0884;08190 P002.0915;11372 P002.0886;11710 P002.0887;08013 P002.0888;08216 P002.0889;11379 P002.0890;11716 P002.0891;11406 P002.0892;11717 P002.0916;11880 P002.0894;11942 P002.0895"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01826 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-560795) 8388608, degreeTerms% "01826 1;01828 -1;07521 -1;07942 -1;07999 -1;08190 -1;11025 -1;11373 -1;11372 -1;11710 -1;11032 -1;11380 -1;11406 -1;11717 -1;11808 -1;11881 -1;11880 -1;11942 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01828 P002.0769;07521 R000.0004;07999 P002.0884;07942 P002.0906;08190 P002.0915;11025 P002.0899;11372 P002.0886;11373 P002.0917;11710 P002.0887;11032 P002.0920;11406 P002.0892;11380 P002.0908;11717 P002.0916;11808 P002.0903;11880 P002.0894;11881 P002.0918;11942 P002.0895"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01826 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (226833) 67108864, degreeTerms% "01826 1;01829 -1;07520 -1;08000 -1;07941 -1;08189 -1;11025 -1;11373 -1;11372 -1;11710 -1;11031 -1;11407 -1;11379 -1;11716 -1;11808 -1;11881 -1;11880 -1;11942 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01829 P002.0769;07520 P002.0897;07941 P002.0882;08000 P002.0898;08189 P002.0883;11025 P002.0899;11372 P002.0886;11373 P002.0917;11710 P002.0887;11031 P002.0901;11379 P002.0890;11407 P002.0902;11716 P002.0891;11808 P002.0903;11880 P002.0894;11881 P002.0918;11942 P002.0895"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows03200
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03216

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01826 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1618531) 67108864, degreeTerms% "01826 1;01827 -1;07551 -1;08014 -1;08013 -1;08216 -1;11032 -1;11380 -1;11406 -1;11717 -1;11031 -1;11407 -1;11379 -1;11716 -1;11808 -1;11881 -1;11880 -1;11942 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01827 P002.0769;07551 P002.0913;08013 P002.0888;08014 P002.0919;08216 P002.0889;11031 P002.0901;11379 P002.0890;11407 P002.0902;11716 P002.0891;11032 P002.0920;11406 P002.0892;11380 P002.0908;11717 P002.0916;11808 P002.0903;11880 P002.0894;11881 P002.0918;11942 P002.0895"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04418 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (1148167) 67108864, degreeTerms% "04418 1;04424 -1;16083 -1;16125 -1;17210 -1;17431 -1;17221 -1;17436 -1;19313 -1;19867 -1;17223 -1;17438 -1;19314 -1;19868 -1;19319 -1;19874 -1;20924 -1;21080 -1;17510 -1;17614 -1;20335 -1;20622 -1;20346 -1;20635 -1;21242 -1;21366 -1;20348 -1;20637 -1;21243 -1;21367 -1;21248 -1;21373 -1;21463 -1;21516 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04424 P002.0880;16083 P006.2106;16125 P006.2107;17210 P006.2108;17431 P006.2109;17221 P006.2110;17436 P006.2111;19313 P006.2112;19867 P006.2113;17223 P006.2114;17438 P006.2115;19314 P006.2116;19868 P006.2117;19319 P006.2118;19874 P006.2119;20924 P006.2120;21080 P006.2121;17510 P006.2122;17614 P006.2123;20335 P006.2124;20622 P006.2125;20346 P006.2126;20635 P006.2127;21242 P006.2128;21366 P006.2129;20348 P006.2130;20637 P006.2131;21243 P006.2132;21367 P006.2133;21248 P006.2172;21373 P006.2173;21463 P006.2136;21516 P006.2137"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.DegreeTransfer.Extensions.x4_255_0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04418 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1341633) 67108864, degreeTerms% "04418 1;04423 -1;16104 -1;16125 -1;17365 -1;17431 -1;17370 -1;17436 -1;19774 -1;19867 -1;17373 -1;17438 -1;19775 -1;19868 -1;19781 -1;19874 -1;21052 -1;21080 -1;17565 -1;17614 -1;20516 -1;20622 -1;20529 -1;20635 -1;21315 -1;21366 -1;20531 -1;20637 -1;21316 -1;21367 -1;21329 -1;21373 -1;21491 -1;21516 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04423 P002.0880;16104 P006.2138;16125 P006.2107;17365 P006.2139;17431 P006.2109;17370 P006.2140;17436 P006.2111;19774 P006.2141;19867 P006.2113;17373 P006.2142;17438 P006.2115;19775 P006.2143;19868 P006.2117;19781 P006.2144;19874 P006.2119;21052 P006.2145;21080 P006.2121;17565 P006.2146;17614 P006.2123;20516 P006.2147;20622 P006.2125;20529 P006.2148;20635 P006.2127;21315 P006.2149;21366 P006.2129;20531 P006.2150;20637 P006.2131;21316 P006.2151;21367 P006.2133;21329 P006.2152;21373 P006.2173;21491 P006.2153;21516 P006.2137"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.DegreeTransfer.Extensions.x4_255_1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04418 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-5270931) 67108864, degreeTerms% "04418 1;04422 -1;17091 -1;17210 -1;17365 -1;17431 -1;19237 -1;19313 -1;19774 -1;19867 -1;19238 -1;19314 -1;19775 -1;19868 -1;20902 -1;20924 -1;21052 -1;21080 -1;20248 -1;20335 -1;20516 -1;20622 -1;21200 -1;21242 -1;21315 -1;21366 -1;21201 -1;21243 -1;21316 -1;21367 -1;21429 -1;21463 -1;21491 -1;21516 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04422 P002.0880;17091 P006.2155;17210 P006.2108;17365 P006.2139;17431 P006.2109;19237 P006.2156;19313 P006.2112;19774 P006.2141;19867 P006.2113;19238 P006.2157;19314 P006.2116;19775 P006.2143;19868 P006.2117;20902 P006.2158;20924 P006.2120;21052 P006.2145;21080 P006.2121;20248 P006.2159;20335 P006.2124;20516 P006.2147;20622 P006.2125;21200 P006.2160;21242 P006.2128;21315 P006.2149;21366 P006.2129;21201 P006.2161;21243 P006.2132;21316 P006.2151;21367 P006.2133;21429 P006.2162;21463 P006.2136;21491 P006.2153;21516 P006.2137"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.DegreeTransfer.Extensions.x4_255_2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04418 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (22689) 2097152, degreeTerms% "04418 1;04421 -1;17096 -1;17221 -1;17370 -1;17436 -1;19237 -1;19313 -1;19774 -1;19867 -1;19243 -1;19319 -1;19781 -1;19874 -1;20902 -1;20924 -1;21052 -1;21080 -1;20259 -1;20346 -1;20529 -1;20635 -1;21200 -1;21242 -1;21315 -1;21366 -1;21212 -1;21248 -1;21329 -1;21373 -1;21429 -1;21463 -1;21491 -1;21516 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04421 P002.0880;17096 P006.2168;17221 P006.2110;17370 P006.2140;17436 P006.2111;19237 P006.2156;19313 P006.2112;19774 P006.2141;19867 P006.2113;19243 P006.2169;19319 P006.2118;19781 P006.2144;19874 P006.2119;20902 P006.2158;20924 P006.2120;21052 P006.2145;21080 P006.2121;20259 P006.2164;20346 P006.2126;20529 P006.2148;20635 P006.2127;21200 P006.2160;21242 P006.2128;21315 P006.2149;21366 P006.2129;21212 P006.2166;21248 P006.2172;21329 P006.2152;21373 P006.2173;21429 P006.2162;21463 P006.2136;21491 P006.2153;21516 P006.2137"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.DegreeTransfer.Extensions.x4_255_3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04418 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-3480191) 67108864, degreeTerms% "04418 1;04420 -1;17098 -1;17223 -1;17373 -1;17438 -1;19238 -1;19314 -1;19775 -1;19868 -1;19243 -1;19319 -1;19781 -1;19874 -1;20902 -1;20924 -1;21052 -1;21080 -1;20261 -1;20348 -1;20531 -1;20637 -1;21201 -1;21243 -1;21316 -1;21367 -1;21212 -1;21248 -1;21329 -1;21373 -1;21429 -1;21463 -1;21491 -1;21516 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04420 P002.0880;17098 P006.2177;17223 P006.2114;17373 P006.2142;17438 P006.2115;19238 P006.2157;19314 P006.2116;19775 P006.2143;19868 P006.2117;19243 P006.2169;19319 P006.2118;19781 P006.2144;19874 P006.2119;20902 P006.2158;20924 P006.2120;21052 P006.2145;21080 P006.2121;20261 P006.2165;20348 P006.2130;20531 P006.2150;20637 P006.2131;21201 P006.2161;21243 P006.2132;21316 P006.2151;21367 P006.2133;21212 P006.2166;21248 P006.2172;21329 P006.2152;21373 P006.2173;21429 P006.2162;21463 P006.2136;21491 P006.2153;21516 P006.2137"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.DegreeTransfer.Extensions.x4_255_4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04418 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (210097) 33554432, degreeTerms% "04418 1;04419 -1;17477 -1;17510 -1;17565 -1;17614 -1;20248 -1;20335 -1;20516 -1;20622 -1;20259 -1;20346 -1;20529 -1;20635 -1;21200 -1;21242 -1;21315 -1;21366 -1;20261 -1;20348 -1;20531 -1;20637 -1;21201 -1;21243 -1;21316 -1;21367 -1;21212 -1;21248 -1;21329 -1;21373 -1;21429 -1;21463 -1;21491 -1;21516 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04419 P002.0880;17477 P006.2163;17510 P006.2122;17565 P006.2146;17614 P006.2123;20248 P006.2159;20335 P006.2124;20516 P006.2147;20622 P006.2125;20259 P006.2164;20346 P006.2126;20529 P006.2148;20635 P006.2127;21200 P006.2160;21242 P006.2128;21315 P006.2149;21366 P006.2129;20261 P006.2165;20348 P006.2130;20531 P006.2150;20637 P006.2131;21201 P006.2161;21243 P006.2132;21316 P006.2151;21367 P006.2133;21212 P006.2166;21248 P006.2172;21329 P006.2152;21373 P006.2173;21429 P006.2162;21463 P006.2136;21491 P006.2153;21516 P006.2137"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.DegreeTransfer.Extensions.x4_255_5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04425 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (1856267) 67108864, degreeTerms% "04425 1;04429 -1;16084 -1;16126 -1;17225 -3;17440 -3;19322 -3;19877 -3;20925 -1;21081 -1;17502 -1;17605 -1;20338 -3;20625 -3;21244 -3;21368 -3;21464 -1;21517 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04429 P002.0880;16084 P006.2106;16126 P006.2107;17225 P006.2108;17440 P006.2109;17225 P006.2110;17440 P006.2111;19322 P006.2112;19877 P006.2113;17225 P006.2114;17440 P006.2115;19322 P006.2116;19877 P006.2117;19322 P006.2118;19877 P006.2119;20925 P006.2120;21081 P006.2121;17502 P006.2122;17605 P006.2123;20338 P006.2124;20625 P006.2125;20338 P006.2126;20625 P006.2127;21244 P006.2128;21368 P006.2129;20338 P006.2130;20625 P006.2131;21244 P006.2132;21368 P006.2133;21244 P006.2134;21368 P006.2135;21464 P006.2136;21517 P006.2137"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.DegreeTransfer.Extensions.x4_255_0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04425 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-965853) 67108864, degreeTerms% "04425 1;04428 -1;16106 -1;16126 -1;17375 -3;17440 -3;19784 -3;19877 -3;21055 -1;21081 -1;17557 -1;17605 -1;20519 -3;20625 -3;21320 -3;21368 -3;21492 -1;21517 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04428 P002.0880;16106 P006.2138;16126 P006.2107;17375 P006.2139;17440 P006.2109;17375 P006.2140;17440 P006.2111;19784 P006.2141;19877 P006.2113;17375 P006.2142;17440 P006.2115;19784 P006.2143;19877 P006.2117;19784 P006.2144;19877 P006.2119;21055 P006.2145;21081 P006.2121;17557 P006.2146;17605 P006.2123;20519 P006.2147;20625 P006.2125;20519 P006.2148;20625 P006.2127;21320 P006.2149;21368 P006.2129;20519 P006.2150;20625 P006.2131;21320 P006.2151;21368 P006.2133;21320 P006.2152;21368 P006.2135;21492 P006.2153;21517 P006.2137"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.DegreeTransfer.Extensions.x4_255_1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04425 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-274345) 16777216, degreeTerms% "04425 1;04427 -1;17100 -1;17225 -1;17375 -1;17440 -1;19246 -2;19322 -2;19784 -2;19877 -2;20905 -1;20925 -1;21055 -1;21081 -1;20251 -1;20338 -1;20519 -1;20625 -1;21205 -2;21244 -2;21320 -2;21368 -2;21430 -1;21464 -1;21492 -1;21517 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04427 P006.2154;17100 P006.2155;17225 P006.2108;17375 P006.2139;17440 P006.2109;19246 P006.2156;19322 P006.2112;19784 P006.2141;19877 P006.2113;19246 P006.2157;19322 P006.2116;19784 P006.2143;19877 P006.2117;20905 P006.2158;20925 P006.2120;21055 P006.2145;21081 P006.2121;20251 P006.2159;20338 P006.2124;20519 P006.2147;20625 P006.2125;21205 P006.2160;21244 P006.2128;21320 P006.2149;21368 P006.2129;21205 P006.2161;21244 P006.2132;21320 P006.2151;21368 P006.2133;21430 P006.2162;21464 P006.2136;21492 P006.2153;21517 P006.2137"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.DegreeTransfer.Extensions.x4_255_2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-274345) 16777216, degreeTerms% "04425 1;04427 -1;17100 -1;17225 -1;17375 -1;17440 -1;19246 -2;19322 -2;19784 -2;19877 -2;20905 -1;20925 -1;21055 -1;21081 -1;20251 -1;20338 -1;20519 -1;20625 -1;21205 -2;21244 -2;21320 -2;21368 -2;21430 -1;21464 -1;21492 -1;21517 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def row11 : WeightedRow := ⟨mkRat (-274345) 16777216, degreeTerms% "04425 1;04427 -1;17100 -1;17225 -1;17375 -1;17440 -1;19246 -2;19322 -2;19784 -2;19877 -2;20905 -1;20925 -1;21055 -1;21081 -1;20251 -1;20338 -1;20519 -1;20625 -1;21205 -2;21244 -2;21320 -2;21368 -2;21430 -1;21464 -1;21492 -1;21517 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04425 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (422225) 67108864, degreeTerms% "04425 1;04426 -1;17470 -1;17502 -1;17557 -1;17605 -1;20251 -3;20338 -3;20519 -3;20625 -3;21205 -3;21244 -3;21320 -3;21368 -3;21430 -1;21464 -1;21492 -1;21517 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04426 P002.0880;17470 P006.2163;17502 P006.2122;17557 P006.2146;17605 P006.2123;20251 P006.2159;20338 P006.2124;20519 P006.2147;20625 P006.2125;20251 P006.2164;20338 P006.2126;20519 P006.2148;20625 P006.2127;21205 P006.2160;21244 P006.2128;21320 P006.2149;21368 P006.2129;20251 P006.2165;20338 P006.2130;20519 P006.2150;20625 P006.2131;21205 P006.2161;21244 P006.2132;21320 P006.2151;21368 P006.2133;21205 P006.2166;21244 P006.2134;21320 P006.2152;21368 P006.2135;21430 P006.2162;21464 P006.2136;21492 P006.2153;21517 P006.2137"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.DegreeTransfer.Extensions.x4_255_5 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04430 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (1568327) 67108864, degreeTerms% "04430 1;04435 -1;16086 -1;16127 -1;17226 -1;17441 -1;17227 -2;17442 -2;19323 -2;19879 -2;19324 -1;19880 -1;20926 -1;21083 -1;17505 -1;17608 -1;20340 -1;20628 -1;20341 -2;20629 -2;21246 -2;21371 -2;21247 -1;21372 -1;21467 -1;21519 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04435 P002.0880;16086 P006.2106;16127 P006.2107;17226 P006.2108;17441 P006.2109;17227 P006.2110;17442 P006.2111;19323 P006.2112;19879 P006.2113;17227 P006.2114;17442 P006.2115;19323 P006.2116;19879 P006.2117;19324 P006.2118;19880 P006.2119;20926 P006.2120;21083 P006.2121;17505 P006.2122;17608 P006.2123;20340 P006.2124;20628 P006.2125;20341 P006.2126;20629 P006.2127;21246 P006.2128;21371 P006.2129;20341 P006.2130;20629 P006.2131;21246 P006.2132;21371 P006.2133;21247 P006.2134;21372 P006.2135;21467 P006.2136;21519 P006.2137"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.DegreeTransfer.Extensions.x4_255_0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04430 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (75725) 16777216, degreeTerms% "04430 1;04434 -1;16105 -1;16127 -1;17376 -1;17441 -1;17378 -2;17442 -2;19786 -2;19879 -2;19787 -1;19880 -1;21057 -1;21083 -1;17560 -1;17608 -1;20522 -1;20628 -1;20523 -2;20629 -2;21323 -2;21371 -2;21324 -1;21372 -1;21494 -1;21519 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04434 P002.0880;16105 P006.2170;16127 P006.2107;17376 P006.2139;17441 P006.2109;17378 P006.2140;17442 P006.2111;19786 P006.2141;19879 P006.2113;17378 P006.2142;17442 P006.2115;19786 P006.2143;19879 P006.2117;19787 P006.2144;19880 P006.2119;21057 P006.2145;21083 P006.2121;17560 P006.2146;17608 P006.2123;20522 P006.2147;20628 P006.2125;20523 P006.2148;20629 P006.2127;21323 P006.2149;21371 P006.2129;20523 P006.2150;20629 P006.2131;21323 P006.2151;21371 P006.2133;21324 P006.2152;21372 P006.2135;21494 P006.2153;21519 P006.2137"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.DegreeTransfer.Extensions.x4_255_1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04430 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1270973) 33554432, degreeTerms% "04430 1;04433 -1;17101 -1;17226 -1;17376 -1;17441 -1;19247 -2;19323 -2;19786 -2;19879 -2;20906 -1;20926 -1;21057 -1;21083 -1;20253 -1;20340 -1;20522 -1;20628 -1;21207 -2;21246 -2;21323 -2;21371 -2;21433 -1;21467 -1;21494 -1;21519 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04433 P002.0880;17101 P006.2155;17226 P006.2108;17376 P006.2139;17441 P006.2109;19247 P006.2156;19323 P006.2112;19786 P006.2141;19879 P006.2113;19247 P006.2157;19323 P006.2116;19786 P006.2143;19879 P006.2117;20906 P006.2158;20926 P006.2120;21057 P006.2145;21083 P006.2121;20253 P006.2159;20340 P006.2124;20522 P006.2147;20628 P006.2125;21207 P006.2160;21246 P006.2128;21323 P006.2149;21371 P006.2129;21207 P006.2161;21246 P006.2132;21323 P006.2151;21371 P006.2133;21433 P006.2162;21467 P006.2136;21494 P006.2153;21519 P006.2137"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.DegreeTransfer.Extensions.x4_255_2 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows03216
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03232

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04430 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-9306135) 67108864, degreeTerms% "04430 1;04432 -1;17102 -1;17227 -1;17378 -1;17442 -1;19247 -1;19323 -1;19786 -1;19879 -1;19248 -1;19324 -1;19787 -1;19880 -1;20906 -1;20926 -1;21057 -1;21083 -1;20254 -1;20341 -1;20523 -1;20629 -1;21207 -1;21246 -1;21323 -1;21371 -1;21208 -1;21247 -1;21324 -1;21372 -1;21433 -1;21467 -1;21494 -1;21519 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04432 P006.2167;17102 P006.2168;17227 P006.2110;17378 P006.2140;17442 P006.2111;19247 P006.2156;19323 P006.2112;19786 P006.2141;19879 P006.2113;19248 P006.2169;19324 P006.2118;19787 P006.2144;19880 P006.2119;20906 P006.2158;20926 P006.2120;21057 P006.2145;21083 P006.2121;20254 P006.2164;20341 P006.2126;20523 P006.2148;20629 P006.2127;21207 P006.2160;21246 P006.2128;21323 P006.2149;21371 P006.2129;21208 P006.2166;21247 P006.2134;21324 P006.2152;21372 P006.2135;21433 P006.2162;21467 P006.2136;21494 P006.2153;21519 P006.2137"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.DegreeTransfer.Extensions.x4_255_3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-9306135) 67108864, degreeTerms% "04430 1;04432 -1;17102 -1;17227 -1;17378 -1;17442 -1;19247 -1;19323 -1;19786 -1;19879 -1;19248 -1;19324 -1;19787 -1;19880 -1;20906 -1;20926 -1;21057 -1;21083 -1;20254 -1;20341 -1;20523 -1;20629 -1;21207 -1;21246 -1;21323 -1;21371 -1;21208 -1;21247 -1;21324 -1;21372 -1;21433 -1;21467 -1;21494 -1;21519 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04430 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-472755) 16777216, degreeTerms% "04430 1;04431 -1;17472 -1;17505 -1;17560 -1;17608 -1;20253 -1;20340 -1;20522 -1;20628 -1;20254 -2;20341 -2;20523 -2;20629 -2;21207 -2;21246 -2;21323 -2;21371 -2;21208 -1;21247 -1;21324 -1;21372 -1;21433 -1;21467 -1;21494 -1;21519 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04431 P002.0880;17472 P006.2163;17505 P006.2122;17560 P006.2146;17608 P006.2123;20253 P006.2159;20340 P006.2124;20522 P006.2147;20628 P006.2125;20254 P006.2164;20341 P006.2126;20523 P006.2148;20629 P006.2127;21207 P006.2160;21246 P006.2128;21323 P006.2149;21371 P006.2129;20254 P006.2165;20341 P006.2130;20523 P006.2150;20629 P006.2131;21207 P006.2161;21246 P006.2132;21323 P006.2151;21371 P006.2133;21208 P006.2166;21247 P006.2134;21324 P006.2152;21372 P006.2135;21433 P006.2162;21467 P006.2136;21494 P006.2153;21519 P006.2137"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.DegreeTransfer.Extensions.x4_255_5 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01782 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-895705) 33554432, degreeTerms% "01782 1;01785 -1;04441 -1;04477 -1;08027 -1;08161 -1;08047 -2;08201 -2;11427 -2;11685 -2;11460 -1;11736 -1;11887 -1;11926 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01785 P002.0769;04441 P002.0905;04477 P002.0881;08027 P002.0898;08161 P002.0883;08047 P002.0906;08201 P002.0885;11427 P002.0900;11685 P002.0887;08047 P002.0907;08201 P002.0889;11427 P002.0902;11685 P002.0891;11460 P002.0908;11736 P002.0893;11887 P002.0904;11926 R000.0005"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01782 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (165623) 67108864, degreeTerms% "01782 1;01789 -1;04398 -1;04477 -1;07915 -1;08161 -1;07986 -2;08201 -2;11345 -2;11685 -2;11399 -1;11736 -1;11862 -1;11926 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01789 P002.0769;04398 P002.0880;04477 P002.0881;07915 P002.0882;08161 P002.0883;07986 P002.0884;08201 P002.0885;11345 P002.0886;11685 P002.0887;07986 P002.0888;08201 P002.0889;11345 P002.0890;11685 P002.0891;11399 P002.0892;11736 P002.0893;11862 R000.0006;11926 R000.0005"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01782 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-434465) 67108864, degreeTerms% "01782 1;01784 -1;07501 -1;08027 -1;07915 -1;08161 -1;11000 -2;11427 -2;11345 -2;11685 -2;11791 -1;11887 -1;11862 -1;11926 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01784 P002.0769;07501 P002.0897;07915 P002.0882;08027 P002.0898;08161 P002.0883;11000 P002.0899;11345 P002.0886;11427 P002.0900;11685 P002.0887;11000 P002.0901;11345 P002.0890;11427 P002.0902;11685 P002.0891;11791 P002.0903;11862 R000.0006;11887 P002.0904;11926 R000.0005"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01782 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-40931) 67108864, degreeTerms% "01782 1;01783 -1;07533 -1;08047 -1;07986 -1;08201 -1;11000 -1;11427 -1;11345 -1;11685 -1;11051 -1;11460 -1;11399 -1;11736 -1;11791 -1;11887 -1;11862 -1;11926 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01783 P002.0909;07533 P002.0910;07986 P002.0884;08047 P002.0906;08201 P002.0885;11000 P002.0899;11345 P002.0886;11427 P002.0900;11685 P002.0887;11051 P002.0911;11399 P002.0892;11460 P002.0908;11736 P002.0893;11791 P002.0903;11862 R000.0006;11887 P002.0904;11926 R000.0005"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-40931) 67108864, degreeTerms% "01782 1;01783 -1;07533 -1;08047 -1;07986 -1;08201 -1;11000 -1;11427 -1;11345 -1;11685 -1;11051 -1;11460 -1;11399 -1;11736 -1;11791 -1;11887 -1;11862 -1;11926 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04436 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1821221) 67108864, degreeTerms% "04436 1;04441 -1;16087 -1;16128 -1;17229 -1;17444 -1;17232 -2;17448 -2;19326 -2;19886 -2;19331 -1;19891 -1;20927 -1;21086 -1;17512 -1;17619 -1;20351 -1;20645 -1;20355 -2;20649 -2;21250 -2;21378 -2;21256 -1;21384 -1;21475 -1;21520 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04441 P002.0880;16087 P006.2106;16128 P006.2107;17229 P006.2108;17444 P006.2109;17232 P006.2110;17448 P006.2111;19326 P006.2112;19886 P006.2113;17232 P006.2114;17448 P006.2115;19326 P006.2116;19886 P006.2117;19331 P006.2118;19891 P006.2119;20927 P006.2120;21086 P006.2121;17512 P006.2122;17619 P006.2123;20351 P006.2124;20645 P006.2125;20355 P006.2126;20649 P006.2127;21250 P006.2128;21378 P006.2129;20355 P006.2130;20649 P006.2131;21250 P006.2132;21378 P006.2133;21256 P006.2134;21384 P006.2135;21475 P006.2136;21520 P006.2137"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.DegreeTransfer.Extensions.x4_255_0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04436 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (428191) 67108864, degreeTerms% "04436 1;04440 -1;16100 -1;16128 -1;17380 -1;17444 -1;17387 -2;17448 -2;19793 -2;19886 -2;19798 -1;19891 -1;21062 -1;21086 -1;17562 -1;17619 -1;20539 -1;20645 -1;20543 -2;20649 -2;21338 -2;21378 -2;21344 -1;21384 -1;21495 -1;21520 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04440 P002.0880;16100 P006.2170;16128 P006.2107;17380 P006.2139;17444 P006.2109;17387 P006.2140;17448 P006.2111;19793 P006.2141;19886 P006.2113;17387 P006.2142;17448 P006.2115;19793 P006.2143;19886 P006.2117;19798 P006.2144;19891 P006.2119;21062 P006.2145;21086 P006.2121;17562 P006.2171;17619 P006.2123;20539 P006.2147;20645 P006.2125;20543 P006.2148;20649 P006.2127;21338 P006.2149;21378 P006.2129;20543 P006.2150;20649 P006.2131;21338 P006.2151;21378 P006.2133;21344 P006.2152;21384 P006.2135;21495 P006.2153;21520 P006.2137"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.DegreeTransfer.Extensions.x4_255_1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04436 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (591859) 67108864, degreeTerms% "04436 1;04439 -1;17104 -1;17229 -1;17380 -1;17444 -1;19250 -2;19326 -2;19793 -2;19886 -2;20908 -1;20927 -1;21062 -1;21086 -1;20264 -1;20351 -1;20539 -1;20645 -1;21216 -2;21250 -2;21338 -2;21378 -2;21441 -1;21475 -1;21495 -1;21520 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04439 P002.0880;17104 P006.2155;17229 P006.2108;17380 P006.2139;17444 P006.2109;19250 P006.2156;19326 P006.2112;19793 P006.2141;19886 P006.2113;19250 P006.2157;19326 P006.2116;19793 P006.2143;19886 P006.2117;20908 P006.2158;20927 P006.2120;21062 P006.2145;21086 P006.2121;20264 P006.2159;20351 P006.2124;20539 P006.2147;20645 P006.2125;21216 P006.2160;21250 P006.2128;21338 P006.2149;21378 P006.2129;21216 P006.2161;21250 P006.2132;21338 P006.2151;21378 P006.2133;21441 P006.2162;21475 P006.2136;21495 P006.2153;21520 P006.2137"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.DegreeTransfer.Extensions.x4_255_2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04436 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-100215) 16777216, degreeTerms% "04436 1;04438 -1;17107 -1;17232 -1;17387 -1;17448 -1;19250 -1;19326 -1;19793 -1;19886 -1;19255 -1;19331 -1;19798 -1;19891 -1;20908 -1;20927 -1;21062 -1;21086 -1;20268 -1;20355 -1;20543 -1;20649 -1;21216 -1;21250 -1;21338 -1;21378 -1;21222 -1;21256 -1;21344 -1;21384 -1;21441 -1;21475 -1;21495 -1;21520 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04438 P006.2167;17107 P006.2168;17232 P006.2110;17387 P006.2140;17448 P006.2111;19250 P006.2156;19326 P006.2112;19793 P006.2141;19886 P006.2113;19255 P006.2169;19331 P006.2118;19798 P006.2144;19891 P006.2119;20908 P006.2158;20927 P006.2120;21062 P006.2145;21086 P006.2121;20268 P006.2164;20355 P006.2126;20543 P006.2148;20649 P006.2127;21216 P006.2160;21250 P006.2128;21338 P006.2149;21378 P006.2129;21222 P006.2166;21256 P006.2134;21344 P006.2152;21384 P006.2135;21441 P006.2162;21475 P006.2136;21495 P006.2153;21520 P006.2137"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.DegreeTransfer.Extensions.x4_255_3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-100215) 16777216, degreeTerms% "04436 1;04438 -1;17107 -1;17232 -1;17387 -1;17448 -1;19250 -1;19326 -1;19793 -1;19886 -1;19255 -1;19331 -1;19798 -1;19891 -1;20908 -1;20927 -1;21062 -1;21086 -1;20268 -1;20355 -1;20543 -1;20649 -1;21216 -1;21250 -1;21338 -1;21378 -1;21222 -1;21256 -1;21344 -1;21384 -1;21441 -1;21475 -1;21495 -1;21520 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04436 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-2579) 8388608, degreeTerms% "04436 1;04437 -1;17479 -1;17512 -1;17562 -1;17619 -1;20264 -1;20351 -1;20539 -1;20645 -1;20268 -2;20355 -2;20543 -2;20649 -2;21216 -2;21250 -2;21338 -2;21378 -2;21222 -1;21256 -1;21344 -1;21384 -1;21441 -1;21475 -1;21495 -1;21520 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04437 P002.0880;17479 P006.2163;17512 P006.2122;17562 P006.2171;17619 P006.2123;20264 P006.2159;20351 P006.2124;20539 P006.2147;20645 P006.2125;20268 P006.2164;20355 P006.2126;20543 P006.2148;20649 P006.2127;21216 P006.2160;21250 P006.2128;21338 P006.2149;21378 P006.2129;20268 P006.2165;20355 P006.2130;20543 P006.2150;20649 P006.2131;21216 P006.2161;21250 P006.2132;21338 P006.2151;21378 P006.2133;21222 P006.2166;21256 P006.2134;21344 P006.2152;21384 P006.2135;21441 P006.2162;21475 P006.2136;21495 P006.2153;21520 P006.2137"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.DegreeTransfer.Extensions.x4_255_5 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01798 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-51767) 4194304, degreeTerms% "01798 1;01801 -1;04447 -1;04482 -1;08034 -2;08173 -2;11433 -1;11691 -1;08053 -1;08206 -1;11440 -2;11698 -2;11893 -1;11931 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01801 P002.0769;04447 P002.0905;04482 P002.0881;08034 P002.0898;08173 P002.0883;08034 P002.0906;08173 P002.0885;11433 P002.0900;11691 P002.0887;08053 P002.0907;08206 P002.0889;11440 P002.0902;11698 P002.0891;11440 P002.0908;11698 P002.0893;11893 P002.0904;11931 R000.0005"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01798 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (156691) 33554432, degreeTerms% "01798 1;01805 -1;04404 -1;04482 -1;07928 -2;08173 -2;11351 -1;11691 -1;07992 -1;08206 -1;11358 -2;11698 -2;11867 -1;11931 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01805 P002.0769;04404 P002.0880;04482 P002.0881;07928 P002.0882;08173 P002.0883;07928 P002.0884;08173 P002.0885;11351 P002.0886;11691 P002.0887;07992 P002.0888;08206 P002.0889;11358 P002.0890;11698 P002.0891;11358 P002.0892;11698 P002.0893;11867 R000.0006;11931 R000.0005"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03232
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03248

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01798 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (100697) 67108864, degreeTerms% "01798 1;01800 -1;07508 -1;08034 -1;07928 -1;08173 -1;11006 -1;11433 -1;11351 -1;11691 -1;11013 -1;11440 -1;11358 -1;11698 -1;11797 -1;11893 -1;11867 -1;11931 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01800 P002.0912;07508 P002.0897;07928 P002.0882;08034 P002.0898;08173 P002.0883;11006 P002.0899;11351 P002.0886;11433 P002.0900;11691 P002.0887;11013 P002.0901;11358 P002.0890;11440 P002.0902;11698 P002.0891;11797 P002.0903;11867 R000.0006;11893 P002.0904;11931 R000.0005"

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

noncomputable def row1 : WeightedRow := ⟨mkRat (100697) 67108864, degreeTerms% "01798 1;01800 -1;07508 -1;08034 -1;07928 -1;08173 -1;11006 -1;11433 -1;11351 -1;11691 -1;11013 -1;11440 -1;11358 -1;11698 -1;11797 -1;11893 -1;11867 -1;11931 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01798 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1638795) 67108864, degreeTerms% "01798 1;01799 -1;07539 -1;08053 -1;07992 -1;08206 -1;11013 -2;11440 -2;11358 -2;11698 -2;11797 -1;11893 -1;11867 -1;11931 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01799 P002.0769;07539 P002.0913;07992 P002.0888;08053 P002.0907;08206 P002.0889;11013 P002.0901;11358 P002.0890;11440 P002.0902;11698 P002.0891;11013 P002.0911;11358 P002.0892;11440 P002.0908;11698 P002.0893;11797 P002.0903;11867 R000.0006;11893 P002.0904;11931 R000.0005"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04442 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-6993) 8388608, degreeTerms% "04442 1;04447 -1;16088 -1;16129 -1;17230 -2;17446 -2;19327 -1;19887 -1;17233 -1;17449 -1;19328 -2;19888 -2;20928 -1;21087 -1;17513 -1;17620 -1;20352 -2;20646 -2;21251 -1;21379 -1;20356 -1;20650 -1;21252 -2;21380 -2;21476 -1;21521 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04447 P002.0880;16088 P006.2106;16129 P006.2107;17230 P006.2108;17446 P006.2109;17230 P006.2110;17446 P006.2111;19327 P006.2112;19887 P006.2113;17233 P006.2114;17449 P006.2115;19328 P006.2116;19888 P006.2117;19328 P006.2118;19888 P006.2119;20928 P006.2120;21087 P006.2121;17513 P006.2122;17620 P006.2123;20352 P006.2124;20646 P006.2125;20352 P006.2126;20646 P006.2127;21251 P006.2128;21379 P006.2129;20356 P006.2130;20650 P006.2131;21252 P006.2132;21380 P006.2133;21252 P006.2134;21380 P006.2135;21476 P006.2136;21521 P006.2137"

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
  DegreeReuse.fromVerified 4 ⟨255, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04442 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-490327) 33554432, degreeTerms% "04442 1;04446 -1;16101 -1;16129 -1;17382 -2;17446 -2;19794 -1;19887 -1;17388 -1;17449 -1;19795 -2;19888 -2;21063 -1;21087 -1;17563 -1;17620 -1;20540 -2;20646 -2;21339 -1;21379 -1;20544 -1;20650 -1;21340 -2;21380 -2;21496 -1;21521 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04446 P002.0880;16101 P006.2170;16129 P006.2107;17382 P006.2139;17446 P006.2109;17382 P006.2140;17446 P006.2111;19794 P006.2141;19887 P006.2113;17388 P006.2142;17449 P006.2115;19795 P006.2143;19888 P006.2117;19795 P006.2144;19888 P006.2119;21063 P006.2145;21087 P006.2121;17563 P006.2171;17620 P006.2123;20540 P006.2147;20646 P006.2125;20540 P006.2148;20646 P006.2127;21339 P006.2149;21379 P006.2129;20544 P006.2150;20650 P006.2131;21340 P006.2151;21380 P006.2133;21340 P006.2152;21380 P006.2135;21496 P006.2153;21521 P006.2137"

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
  DegreeReuse.fromVerified 4 ⟨255, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04442 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-125001) 67108864, degreeTerms% "04442 1;04445 -1;17105 -1;17230 -1;17382 -1;17446 -1;19251 -1;19327 -1;19794 -1;19887 -1;19252 -1;19328 -1;19795 -1;19888 -1;20909 -1;20928 -1;21063 -1;21087 -1;20265 -1;20352 -1;20540 -1;20646 -1;21217 -1;21251 -1;21339 -1;21379 -1;21218 -1;21252 -1;21340 -1;21380 -1;21442 -1;21476 -1;21496 -1;21521 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04445 P006.2176;17105 P006.2155;17230 P006.2108;17382 P006.2139;17446 P006.2109;19251 P006.2156;19327 P006.2112;19794 P006.2141;19887 P006.2113;19252 P006.2157;19328 P006.2116;19795 P006.2143;19888 P006.2117;20909 P006.2158;20928 P006.2120;21063 P006.2145;21087 P006.2121;20265 P006.2159;20352 P006.2124;20540 P006.2147;20646 P006.2125;21217 P006.2160;21251 P006.2128;21339 P006.2149;21379 P006.2129;21218 P006.2161;21252 P006.2132;21340 P006.2151;21380 P006.2133;21442 P006.2162;21476 P006.2136;21496 P006.2153;21521 P006.2137"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.DegreeTransfer.Extensions.x4_255_2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-125001) 67108864, degreeTerms% "04442 1;04445 -1;17105 -1;17230 -1;17382 -1;17446 -1;19251 -1;19327 -1;19794 -1;19887 -1;19252 -1;19328 -1;19795 -1;19888 -1;20909 -1;20928 -1;21063 -1;21087 -1;20265 -1;20352 -1;20540 -1;20646 -1;21217 -1;21251 -1;21339 -1;21379 -1;21218 -1;21252 -1;21340 -1;21380 -1;21442 -1;21476 -1;21496 -1;21521 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04442 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-296197) 16777216, degreeTerms% "04442 1;04444 -1;17108 -1;17233 -1;17388 -1;17449 -1;19252 -2;19328 -2;19795 -2;19888 -2;20909 -1;20928 -1;21063 -1;21087 -1;20269 -1;20356 -1;20544 -1;20650 -1;21218 -2;21252 -2;21340 -2;21380 -2;21442 -1;21476 -1;21496 -1;21521 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04444 P002.0880;17108 P006.2177;17233 P006.2114;17388 P006.2142;17449 P006.2115;19252 P006.2157;19328 P006.2116;19795 P006.2143;19888 P006.2117;19252 P006.2169;19328 P006.2118;19795 P006.2144;19888 P006.2119;20909 P006.2158;20928 P006.2120;21063 P006.2145;21087 P006.2121;20269 P006.2165;20356 P006.2130;20544 P006.2150;20650 P006.2131;21218 P006.2161;21252 P006.2132;21340 P006.2151;21380 P006.2133;21218 P006.2166;21252 P006.2134;21340 P006.2152;21380 P006.2135;21442 P006.2162;21476 P006.2136;21496 P006.2153;21521 P006.2137"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.DegreeTransfer.Extensions.x4_255_4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04442 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-444121) 67108864, degreeTerms% "04442 1;04443 -1;17480 -1;17513 -1;17563 -1;17620 -1;20265 -2;20352 -2;20540 -2;20646 -2;21217 -1;21251 -1;21339 -1;21379 -1;20269 -1;20356 -1;20544 -1;20650 -1;21218 -2;21252 -2;21340 -2;21380 -2;21442 -1;21476 -1;21496 -1;21521 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04443 P002.0880;17480 P006.2163;17513 P006.2122;17563 P006.2171;17620 P006.2123;20265 P006.2159;20352 P006.2124;20540 P006.2147;20646 P006.2125;20265 P006.2164;20352 P006.2126;20540 P006.2148;20646 P006.2127;21217 P006.2160;21251 P006.2128;21339 P006.2149;21379 P006.2129;20269 P006.2165;20356 P006.2130;20544 P006.2150;20650 P006.2131;21218 P006.2161;21252 P006.2132;21340 P006.2151;21380 P006.2133;21218 P006.2166;21252 P006.2134;21340 P006.2152;21380 P006.2135;21442 P006.2162;21476 P006.2136;21496 P006.2153;21521 P006.2137"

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
  DegreeReuse.fromVerified 4 ⟨510, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04448 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (1937888450701730636500308849283809137) 48576533260022579878717058408018608128, degreeTerms% "04448 1;04452 -1;16108 -1;16130 -1;17568 -1;17623 -1;17579 -3;17630 -3;20696 -3;20764 -3;20704 -3;20772 -3;21422 -3;21484 -3;21430 -1;21492 -1;21529 -1;21546 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04452 P002.0837;16108 R000.0007;16130 R000.0008;17568 R000.0009;17623 R000.0010;17579 R000.0011;17630 R000.0012;20696 R000.0013;20764 R000.0014;17579 R000.0015;17630 R000.0016;20696 R000.0017;20764 R000.0018;20704 R000.0019;20772 R000.0020;21422 R000.0021;21484 R000.0022;17579 R000.0023;17630 R000.0024;20696 R000.0025;20764 R000.0026;20704 R000.0027;20772 R000.0028;21422 R000.0029;21484 R000.0030;20704 R000.0031;20772 R000.0032;21422 R000.0033;21484 R000.0034;21430 R000.0035;21492 R000.0036;21529 R000.0037;21546 R000.0038"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.DegreeTransfer.More.x4_510_0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨510, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04448 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-885202470583818612600513630049) 20282409603651670423947251286016, degreeTerms% "04448 1;04451 -1;16115 -1;16130 -1;17585 -1;17623 -1;17588 -3;17630 -3;20710 -3;20764 -3;20715 -3;20772 -3;21434 -3;21484 -3;21439 -1;21492 -1;21535 -1;21546 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04451 P002.0837;16115 R000.0039;16130 R000.0008;17585 R000.0040;17623 R000.0010;17588 R000.0041;17630 R000.0012;20710 R000.0042;20764 R000.0014;17588 R000.0043;17630 R000.0016;20710 R000.0044;20764 R000.0018;20715 R000.0045;20772 R000.0020;21434 R000.0046;21484 R000.0022;17588 R000.0047;17630 R000.0024;20710 R000.0048;20764 R000.0026;20715 R000.0049;20772 R000.0028;21434 R000.0050;21484 R000.0030;20715 R000.0051;20772 R000.0032;21434 R000.0052;21484 R000.0034;21439 R000.0053;21492 R000.0036;21535 R000.0054;21546 R000.0038"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.DegreeTransfer.More.x4_510_1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨510, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04448 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-3153086512936056933557846488187548145) 48576533260022579878717058408018608128, degreeTerms% "04448 1;04450 -1;17516 -1;17568 -1;17585 -1;17623 -1;20656 -3;20696 -3;20710 -3;20764 -3;21386 -3;21422 -3;21434 -3;21484 -3;21522 -1;21529 -1;21535 -1;21546 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04450 P002.0837;17516 R000.0055;17568 R000.0009;17585 R000.0040;17623 R000.0010;20656 R000.0056;20696 R000.0013;20710 R000.0042;20764 R000.0014;20656 R000.0057;20696 R000.0017;20710 R000.0044;20764 R000.0018;21386 R000.0058;21422 R000.0021;21434 R000.0046;21484 R000.0022;20656 R000.0059;20696 R000.0025;20710 R000.0048;20764 R000.0026;21386 R000.0060;21422 R000.0029;21434 R000.0050;21484 R000.0030;21386 R000.0061;21422 R000.0033;21434 R000.0052;21484 R000.0034;21522 R000.0062;21529 R000.0037;21535 R000.0054;21546 R000.0038"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.DegreeTransfer.More.x4_510_2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨510, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04448 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1327898993087417453650900966741822379) 48576533260022579878717058408018608128, degreeTerms% "04448 1;04449 -1;17521 -1;17579 -1;17588 -1;17630 -1;20656 -1;20696 -1;20710 -1;20764 -1;20664 -2;20704 -2;20715 -2;20772 -2;21386 -2;21422 -2;21434 -2;21484 -2;21394 -1;21430 -1;21439 -1;21492 -1;21522 -1;21529 -1;21535 -1;21546 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04449 R000.0063;17521 R000.0064;17579 R000.0011;17588 R000.0041;17630 R000.0012;20656 R000.0056;20696 R000.0013;20710 R000.0042;20764 R000.0014;20664 R000.0065;20704 R000.0019;20715 R000.0045;20772 R000.0020;21386 R000.0058;21422 R000.0021;21434 R000.0046;21484 R000.0022;20664 R000.0066;20704 R000.0027;20715 R000.0049;20772 R000.0028;21386 R000.0060;21422 R000.0029;21434 R000.0050;21484 R000.0030;21394 R000.0067;21430 R000.0035;21439 R000.0053;21492 R000.0036;21522 R000.0062;21529 R000.0037;21535 R000.0054;21546 R000.0038"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.DegreeTransfer.More.x4_510_3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-917251) 33554432, degreeTerms% "04448 1;04449 -1;17521 -1;17579 -1;17588 -1;17630 -1;20656 -1;20696 -1;20710 -1;20764 -1;20664 -2;20704 -2;20715 -2;20772 -2;21386 -2;21422 -2;21434 -2;21484 -2;21394 -1;21430 -1;21439 -1;21492 -1;21522 -1;21529 -1;21535 -1;21546 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def row14 : WeightedRow := ⟨mkRat (-917251) 33554432, degreeTerms% "04448 1;04449 -1;17521 -1;17579 -1;17588 -1;17630 -1;20656 -1;20696 -1;20710 -1;20764 -1;20664 -2;20704 -2;20715 -2;20772 -2;21386 -2;21422 -2;21434 -2;21484 -2;21394 -1;21430 -1;21439 -1;21492 -1;21522 -1;21529 -1;21535 -1;21546 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨510, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04453 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (226773794467482527718331751656669849) 13856374333745918986868891555570122752, degreeTerms% "04453 1;04457 -1;16109 -1;16131 -1;17570 -2;17625 -2;20697 -1;20765 -1;17580 -2;17631 -2;20698 -4;20766 -4;21423 -2;21485 -2;20705 -1;20773 -1;21424 -2;21486 -2;21530 -1;21547 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04457 P002.0837;16109 R000.0007;16131 R000.0008;17570 R000.0009;17625 R000.0010;17570 R000.0011;17625 R000.0012;20697 R000.0013;20765 R000.0014;17580 R000.0015;17631 R000.0016;20698 R000.0017;20766 R000.0018;20698 R000.0019;20766 R000.0020;21423 R000.0021;21485 R000.0022;17580 R000.0023;17631 R000.0024;20698 R000.0025;20766 R000.0026;20698 R000.0027;20766 R000.0028;21423 R000.0029;21485 R000.0030;20705 R000.0031;20773 R000.0032;21424 R000.0033;21486 R000.0034;21424 R000.0035;21486 R000.0036;21530 R000.0037;21547 R000.0038"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.DegreeTransfer.More.x4_510_0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03248
end
