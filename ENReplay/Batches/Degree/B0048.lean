module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127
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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import ENReplay.Keys.P004
public import ENReplay.Keys.P009
public import ENReplay.Keys.P014
public import ENReplay.Keys.P015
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
public import ENReplay.Keys.P010
public import ENReplay.Keys.P016

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows03072

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04330 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3989645) 67108864, degreeTerms% "04330 1;04335 -1;16067 -1;16110 -1;17169 -1;17394 -1;17181 -2;17401 -2;19269 -2;19813 -2;19276 -1;19821 -1;20900 -1;21049 -1;17485 -1;17575 -1;20284 -1;20560 -1;20291 -2;20568 -2;21198 -2;21312 -2;21206 -1;21321 -1;21405 -1;21470 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04335 P002.0836;16067 P006.2029;16110 P006.2030;17169 P006.2031;17394 P006.2032;17181 P006.2033;17401 P006.2034;19269 P006.2035;19813 P006.2036;17181 P006.2037;17401 P006.2038;19269 P006.2039;19813 P006.2040;19276 P006.2041;19821 P006.2042;20900 P006.2043;21049 P006.2044;17485 P006.2045;17575 P006.2046;20284 P006.2047;20560 P006.2048;20291 P006.2049;20568 P006.2050;21198 P006.2051;21312 P006.2052;20291 P006.2053;20568 P006.2054;21198 P006.2055;21312 P006.2056;21206 P006.2057;21321 P006.2058;21405 P006.2059;21470 P006.2060"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.DegreeTransfer.Extensions.x4_254_0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04330 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (6109825659660146707217949073656815) 4618791444581972995622963851856707584, degreeTerms% "04330 1;04334 -1;16091 -1;16110 -1;17323 -1;17394 -1;17330 -2;17401 -2;19729 -2;19813 -2;19737 -1;19821 -1;21028 -1;21049 -1;17543 -1;17575 -1;20464 -1;20560 -1;20472 -2;20568 -2;21277 -2;21312 -2;21283 -1;21321 -1;21436 -1;21470 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04334 P002.0836;16091 P006.2061;16110 P006.2030;17323 P006.2062;17394 P006.2032;17330 P006.2063;17401 P006.2034;19729 P006.2064;19813 P006.2036;17330 P006.2065;17401 P006.2038;19729 P006.2066;19813 P006.2040;19737 P006.2067;19821 P006.2042;21028 P006.2068;21049 P006.2044;17543 P006.2069;17575 P006.2046;20464 P006.2070;20560 P006.2048;20472 P006.2071;20568 P006.2050;21277 P006.2072;21312 P006.2052;20472 P006.2073;20568 P006.2054;21277 P006.2074;21312 P006.2056;21283 P006.2096;21321 P006.2058;21436 P006.2076;21470 P006.2060"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.DegreeTransfer.Extensions.x4_254_1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04330 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (417109206023609230678638368295106979) 13856374333745918986868891555570122752, degreeTerms% "04330 1;04333 -1;17058 -1;17169 -1;17323 -1;17394 -1;19201 -2;19269 -2;19729 -2;19813 -2;20884 -1;20900 -1;21028 -1;21049 -1;20206 -1;20284 -1;20464 -1;20560 -1;21169 -2;21198 -2;21277 -2;21312 -2;21388 -1;21405 -1;21436 -1;21470 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04333 P002.0836;17058 P006.2077;17169 P006.2031;17323 P006.2062;17394 P006.2032;19201 P006.2078;19269 P006.2035;19729 P006.2064;19813 P006.2036;19201 P006.2079;19269 P006.2039;19729 P006.2066;19813 P006.2040;20884 P006.2080;20900 P006.2043;21028 P006.2068;21049 P006.2044;20206 P006.2081;20284 P006.2047;20464 P006.2070;20560 P006.2048;21169 P006.2082;21198 P006.2051;21277 P006.2072;21312 P006.2052;21169 P006.2083;21198 P006.2055;21277 P006.2074;21312 P006.2056;21388 P006.2084;21405 P006.2059;21436 P006.2076;21470 P006.2060"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.DegreeTransfer.Extensions.x4_254_2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04330 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (3238215) 67108864, degreeTerms% "04330 1;04332 -1;17064 -1;17181 -1;17330 -1;17401 -1;19201 -1;19269 -1;19729 -1;19813 -1;19208 -1;19276 -1;19737 -1;19821 -1;20884 -1;20900 -1;21028 -1;21049 -1;20213 -1;20291 -1;20472 -1;20568 -1;21169 -1;21198 -1;21277 -1;21312 -1;21174 -1;21206 -1;21283 -1;21321 -1;21388 -1;21405 -1;21436 -1;21470 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04332 P006.2085;17064 P006.2086;17181 P006.2033;17330 P006.2063;17401 P006.2034;19201 P006.2078;19269 P006.2035;19729 P006.2064;19813 P006.2036;19208 P006.2087;19276 P006.2041;19737 P006.2067;19821 P006.2042;20884 P006.2080;20900 P006.2043;21028 P006.2068;21049 P006.2044;20213 P006.2088;20291 P006.2049;20472 P006.2071;20568 P006.2050;21169 P006.2082;21198 P006.2051;21277 P006.2072;21312 P006.2052;21174 P006.2097;21206 P006.2057;21283 P006.2096;21321 P006.2058;21388 P006.2084;21405 P006.2059;21436 P006.2076;21470 P006.2060"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.DegreeTransfer.Extensions.x4_254_3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (3238215) 67108864, degreeTerms% "04330 1;04332 -1;17064 -1;17181 -1;17330 -1;17401 -1;19201 -1;19269 -1;19729 -1;19813 -1;19208 -1;19276 -1;19737 -1;19821 -1;20884 -1;20900 -1;21028 -1;21049 -1;20213 -1;20291 -1;20472 -1;20568 -1;21169 -1;21198 -1;21277 -1;21312 -1;21174 -1;21206 -1;21283 -1;21321 -1;21388 -1;21405 -1;21436 -1;21470 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04330 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (454819560095311635407418275688064853) 13856374333745918986868891555570122752, degreeTerms% "04330 1;04331 -1;17453 -1;17485 -1;17543 -1;17575 -1;20206 -1;20284 -1;20464 -1;20560 -1;20213 -2;20291 -2;20472 -2;20568 -2;21169 -2;21198 -2;21277 -2;21312 -2;21174 -1;21206 -1;21283 -1;21321 -1;21388 -1;21405 -1;21436 -1;21470 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04331 P002.0836;17453 P006.2090;17485 P006.2045;17543 P006.2069;17575 P006.2046;20206 P006.2081;20284 P006.2047;20464 P006.2070;20560 P006.2048;20213 P006.2088;20291 P006.2049;20472 P006.2071;20568 P006.2050;21169 P006.2082;21198 P006.2051;21277 P006.2072;21312 P006.2052;20213 P006.2091;20291 P006.2053;20472 P006.2073;20568 P006.2054;21169 P006.2083;21198 P006.2055;21277 P006.2074;21312 P006.2056;21174 P006.2097;21206 P006.2057;21283 P006.2096;21321 P006.2058;21388 P006.2084;21405 P006.2059;21436 P006.2076;21470 P006.2060"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.DegreeTransfer.Extensions.x4_254_5 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01733 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1277449) 67108864, degreeTerms% "01733 1;01736 -1;04341 -1;04461 -1;07735 -1;08089 -1;07807 -2;08122 -2;11141 -2;11550 -2;11188 -1;11587 -1;11814 -1;11897 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01736 P002.0709;04341 P002.0852;04461 P002.0837;07735 P002.0853;08089 P002.0839;07807 P002.0854;08122 P002.0841;11141 P002.0855;11550 P002.0843;07807 P002.0856;08122 P002.0845;11141 P002.0857;11550 P002.0847;11188 P002.0858;11587 P002.0849;11814 P002.0859;11897 P002.0851"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01733 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (259287) 33554432, degreeTerms% "01733 1;01737 -1;04340 -1;04461 -1;07734 -1;08089 -1;07806 -2;08122 -2;11140 -2;11550 -2;11187 -1;11587 -1;11812 -1;11897 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01737 P002.0709;04340 P002.0836;04461 P002.0837;07734 P002.0838;08089 P002.0839;07806 P002.0840;08122 P002.0841;11140 P002.0842;11550 P002.0843;07806 P002.0844;08122 P002.0845;11140 P002.0846;11550 P002.0847;11187 P002.0848;11587 P002.0849;11812 P002.0850;11897 P002.0851"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01733 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2584845) 67108864, degreeTerms% "01733 1;01735 -1;07424 -1;07735 -1;07734 -1;08089 -1;10935 -2;11141 -2;11140 -2;11550 -2;11766 -1;11814 -1;11812 -1;11897 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01735 P002.0709;07424 P002.0860;07734 P002.0838;07735 P002.0853;08089 P002.0839;10935 P002.0870;11140 P002.0842;11141 P002.0855;11550 P002.0843;10935 P002.0871;11140 P002.0846;11141 P002.0857;11550 P002.0847;11766 P002.0863;11812 P002.0850;11814 P002.0859;11897 P002.0851"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01733 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1688527) 67108864, degreeTerms% "01733 1;01734 -1;07456 -1;07807 -1;07806 -1;08122 -1;10935 -1;11141 -1;11140 -1;11550 -1;10966 -1;11188 -1;11187 -1;11587 -1;11766 -1;11814 -1;11812 -1;11897 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01734 P002.0763;07456 P002.0864;07806 P002.0840;07807 P002.0854;08122 P002.0841;10935 P002.0870;11140 P002.0842;11141 P002.0855;11550 P002.0843;10966 P002.0865;11187 P002.0848;11188 P002.0858;11587 P002.0849;11766 P002.0863;11812 P002.0850;11814 P002.0859;11897 P002.0851"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-1688527) 67108864, degreeTerms% "01733 1;01734 -1;07456 -1;07807 -1;07806 -1;08122 -1;10935 -1;11141 -1;11140 -1;11550 -1;10966 -1;11188 -1;11187 -1;11587 -1;11766 -1;11814 -1;11812 -1;11897 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04336 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-505) 8388608, degreeTerms% "04336 1;04341 -1;16068 -1;16111 -1;17170 -1;17395 -1;17183 -2;17403 -2;19270 -2;19815 -2;19278 -1;19824 -1;20903 -1;21053 -1;17490 -1;17582 -1;20286 -1;20563 -1;20299 -2;20578 -2;21202 -2;21317 -2;21210 -1;21326 -1;21409 -1;21471 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04341 P002.0836;16068 P006.2029;16111 P006.2030;17170 P006.2031;17395 P006.2032;17183 P006.2033;17403 P006.2034;19270 P006.2035;19815 P006.2036;17183 P006.2037;17403 P006.2038;19270 P006.2039;19815 P006.2040;19278 P006.2041;19824 P006.2042;20903 P006.2043;21053 P006.2044;17490 P006.2045;17582 P006.2046;20286 P006.2047;20563 P006.2048;20299 P006.2049;20578 P006.2050;21202 P006.2051;21317 P006.2052;20299 P006.2053;20578 P006.2054;21202 P006.2055;21317 P006.2056;21210 P006.2057;21326 P006.2058;21409 P006.2059;21471 P006.2060"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.DegreeTransfer.Extensions.x4_254_0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04336 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1271615774199633575663396984521) 20282409603651670423947251286016, degreeTerms% "04336 1;04340 -1;16092 -1;16111 -1;17324 -1;17395 -1;17333 -2;17403 -2;19731 -2;19815 -2;19740 -1;19824 -1;21030 -1;21053 -1;17549 -1;17582 -1;20467 -1;20563 -1;20482 -2;20578 -2;21279 -2;21317 -2;21288 -1;21326 -1;21437 -1;21471 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04340 P002.0836;16092 P006.2061;16111 P006.2030;17324 P006.2062;17395 P006.2032;17333 P006.2063;17403 P006.2034;19731 P006.2064;19815 P006.2036;17333 P006.2065;17403 P006.2038;19731 P006.2066;19815 P006.2040;19740 P006.2067;19824 P006.2042;21030 P006.2068;21053 P006.2044;17549 P006.2069;17582 P006.2046;20467 P006.2070;20563 P006.2048;20482 P006.2071;20578 P006.2050;21279 P006.2072;21317 P006.2052;20482 P006.2073;20578 P006.2054;21279 P006.2074;21317 P006.2056;21288 P006.2075;21326 P006.2058;21437 P006.2076;21471 P006.2060"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.DegreeTransfer.Extensions.x4_254_1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04336 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (3306471) 67108864, degreeTerms% "04336 1;04339 -1;17059 -1;17170 -1;17324 -1;17395 -1;19202 -2;19270 -2;19731 -2;19815 -2;20885 -1;20903 -1;21030 -1;21053 -1;20208 -1;20286 -1;20467 -1;20563 -1;21170 -2;21202 -2;21279 -2;21317 -2;21392 -1;21409 -1;21437 -1;21471 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04339 P002.0836;17059 P006.2077;17170 P006.2031;17324 P006.2062;17395 P006.2032;19202 P006.2078;19270 P006.2035;19731 P006.2064;19815 P006.2036;19202 P006.2079;19270 P006.2039;19731 P006.2066;19815 P006.2040;20885 P006.2080;20903 P006.2043;21030 P006.2068;21053 P006.2044;20208 P006.2081;20286 P006.2047;20467 P006.2070;20563 P006.2048;21170 P006.2082;21202 P006.2051;21279 P006.2072;21317 P006.2052;21170 P006.2083;21202 P006.2055;21279 P006.2074;21317 P006.2056;21392 P006.2084;21409 P006.2059;21437 P006.2076;21471 P006.2060"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.DegreeTransfer.Extensions.x4_254_2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04336 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (996409) 16777216, degreeTerms% "04336 1;04338 -1;17066 -1;17183 -1;17333 -1;17403 -1;19202 -1;19270 -1;19731 -1;19815 -1;19210 -1;19278 -1;19740 -1;19824 -1;20885 -1;20903 -1;21030 -1;21053 -1;20221 -1;20299 -1;20482 -1;20578 -1;21170 -1;21202 -1;21279 -1;21317 -1;21178 -1;21210 -1;21288 -1;21326 -1;21392 -1;21409 -1;21437 -1;21471 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04338 P006.2085;17066 P006.2086;17183 P006.2033;17333 P006.2063;17403 P006.2034;19202 P006.2078;19270 P006.2035;19731 P006.2064;19815 P006.2036;19210 P006.2087;19278 P006.2041;19740 P006.2067;19824 P006.2042;20885 P006.2080;20903 P006.2043;21030 P006.2068;21053 P006.2044;20221 P006.2088;20299 P006.2049;20482 P006.2071;20578 P006.2050;21170 P006.2082;21202 P006.2051;21279 P006.2072;21317 P006.2052;21178 P006.2089;21210 P006.2057;21288 P006.2075;21326 P006.2058;21392 P006.2084;21409 P006.2059;21437 P006.2076;21471 P006.2060"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.DegreeTransfer.Extensions.x4_254_3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (996409) 16777216, degreeTerms% "04336 1;04338 -1;17066 -1;17183 -1;17333 -1;17403 -1;19202 -1;19270 -1;19731 -1;19815 -1;19210 -1;19278 -1;19740 -1;19824 -1;20885 -1;20903 -1;21030 -1;21053 -1;20221 -1;20299 -1;20482 -1;20578 -1;21170 -1;21202 -1;21279 -1;21317 -1;21178 -1;21210 -1;21288 -1;21326 -1;21392 -1;21409 -1;21437 -1;21471 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows03072
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03088

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04336 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (188486555213851571174687228287119827) 1539597148193990998540987950618902528, degreeTerms% "04336 1;04337 -1;17458 -1;17490 -1;17549 -1;17582 -1;20208 -1;20286 -1;20467 -1;20563 -1;20221 -2;20299 -2;20482 -2;20578 -2;21170 -2;21202 -2;21279 -2;21317 -2;21178 -1;21210 -1;21288 -1;21326 -1;21392 -1;21409 -1;21437 -1;21471 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04337 P002.0836;17458 P006.2090;17490 P006.2045;17549 P006.2069;17582 P006.2046;20208 P006.2081;20286 P006.2047;20467 P006.2070;20563 P006.2048;20221 P006.2088;20299 P006.2049;20482 P006.2071;20578 P006.2050;21170 P006.2082;21202 P006.2051;21279 P006.2072;21317 P006.2052;20221 P006.2091;20299 P006.2053;20482 P006.2073;20578 P006.2054;21170 P006.2083;21202 P006.2055;21279 P006.2074;21317 P006.2056;21178 P006.2089;21210 P006.2057;21288 P006.2075;21326 P006.2058;21392 P006.2084;21409 P006.2059;21437 P006.2076;21471 P006.2060"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.DegreeTransfer.Extensions.x4_254_5 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01745 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-642835) 67108864, degreeTerms% "01745 1;01749 -1;04348 -1;04465 -1;07742 -1;08100 -1;07800 -1;08099 -1;11148 -1;11555 -1;07814 -1;08126 -1;11155 -1;11562 -1;11182 -1;11561 -1;11821 -1;11902 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01749 P002.0709;04348 P006.2098;04465 P002.0837;07800 P002.0853;08099 P002.0839;07742 P002.0854;08100 P002.0873;11148 P002.0875;11555 P002.0843;07814 P002.0877;08126 P002.0845;11182 P002.0857;11561 P002.0847;11155 P002.0858;11562 P002.0874;11821 P002.0876;11902 P002.0851"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01745 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2220413) 67108864, degreeTerms% "01745 1;01750 -1;04347 -1;04465 -1;07799 -1;08100 -1;07741 -1;08099 -1;11147 -1;11555 -1;07813 -1;08126 -1;11181 -1;11562 -1;11154 -1;11561 -1;11819 -1;11902 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01750 P002.0709;04347 P002.0836;04465 P002.0837;07741 P002.0838;08099 P002.0839;07799 P002.0840;08100 P002.0873;11147 P002.0842;11555 P002.0843;07813 P002.0844;08126 P002.0845;11154 P002.0846;11561 P002.0847;11181 P002.0848;11562 P002.0874;11819 P002.0850;11902 P002.0851"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01745 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-5609987) 67108864, degreeTerms% "01745 1;01747 -1;07431 -1;07742 -1;07799 -1;08100 -1;10948 -1;11148 -1;11147 -1;11555 -1;10955 -1;11155 -1;11181 -1;11562 -1;11771 -1;11821 -1;11819 -1;11902 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01747 P002.0709;07431 P006.2099;07799 P002.0840;07742 P002.0854;08100 P002.0873;10948 P002.0870;11147 P002.0842;11148 P002.0875;11555 P002.0843;10955 P002.0878;11181 P002.0848;11155 P002.0858;11562 P002.0874;11771 P002.0863;11819 P002.0850;11821 P002.0876;11902 P002.0851"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01745 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (395025) 16777216, degreeTerms% "01745 1;01748 -1;07430 -1;07800 -1;07741 -1;08099 -1;10948 -1;11148 -1;11147 -1;11555 -1;10954 -1;11182 -1;11154 -1;11561 -1;11771 -1;11821 -1;11819 -1;11902 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01748 P002.0709;07430 P002.0860;07741 P002.0838;07800 P002.0853;08099 P002.0839;10948 P002.0870;11147 P002.0842;11148 P002.0875;11555 P002.0843;10954 P002.0862;11154 P002.0846;11182 P002.0857;11561 P002.0847;11771 P002.0863;11819 P002.0850;11821 P002.0876;11902 P002.0851"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01745 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-928373) 16777216, degreeTerms% "01745 1;01746 -1;07461 -1;07814 -1;07813 -1;08126 -1;10955 -1;11155 -1;11181 -1;11562 -1;10954 -1;11182 -1;11154 -1;11561 -1;11771 -1;11821 -1;11819 -1;11902 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01746 P002.0709;07461 P002.0868;07813 P002.0844;07814 P002.0877;08126 P002.0845;10954 P002.0862;11154 P002.0846;11182 P002.0857;11561 P002.0847;10955 P002.0878;11181 P002.0848;11155 P002.0858;11562 P002.0874;11771 P002.0863;11819 P002.0850;11821 P002.0876;11902 P002.0851"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04342 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (345662830398054163275087509229) 2535301200456458802993406410752, degreeTerms% "04342 1;04348 -1;16069 -1;16112 -1;17171 -1;17397 -1;17182 -1;17402 -1;19271 -1;19816 -1;17184 -1;17404 -1;19272 -1;19817 -1;19277 -1;19823 -1;20904 -1;21054 -1;17491 -1;17583 -1;20287 -1;20564 -1;20298 -1;20577 -1;21203 -1;21318 -1;20300 -1;20579 -1;21204 -1;21319 -1;21209 -1;21325 -1;21410 -1;21472 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04348 P002.0836;16069 P006.2029;16112 P006.2030;17171 P006.2031;17397 P006.2032;17182 P006.2033;17402 P006.2034;19271 P006.2035;19816 P006.2036;17184 P006.2037;17404 P006.2038;19272 P006.2039;19817 P006.2040;19277 P006.2041;19823 P006.2042;20904 P006.2043;21054 P006.2044;17491 P006.2045;17583 P006.2046;20287 P006.2047;20564 P006.2048;20298 P006.2049;20577 P006.2050;21203 P006.2051;21318 P006.2052;20300 P006.2053;20579 P006.2054;21204 P006.2055;21319 P006.2056;21209 P006.2057;21325 P006.2058;21410 P006.2059;21472 P006.2060"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.DegreeTransfer.Extensions.x4_254_0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04342 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-3754873241410908963894132723917) 20282409603651670423947251286016, degreeTerms% "04342 1;04347 -1;16093 -1;16112 -1;17326 -1;17397 -1;17331 -1;17402 -1;19732 -1;19816 -1;17334 -1;17404 -1;19733 -1;19817 -1;19739 -1;19823 -1;21031 -1;21054 -1;17550 -1;17583 -1;20468 -1;20564 -1;20481 -1;20577 -1;21280 -1;21318 -1;20483 -1;20579 -1;21281 -1;21319 -1;21287 -1;21325 -1;21438 -1;21472 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04347 P002.0836;16093 P006.2061;16112 P006.2030;17326 P006.2062;17397 P006.2032;17331 P006.2063;17402 P006.2034;19732 P006.2064;19816 P006.2036;17334 P006.2065;17404 P006.2038;19733 P006.2066;19817 P006.2040;19739 P006.2067;19823 P006.2042;21031 P006.2068;21054 P006.2044;17550 P006.2069;17583 P006.2046;20468 P006.2070;20564 P006.2048;20481 P006.2071;20577 P006.2050;21280 P006.2072;21318 P006.2052;20483 P006.2073;20579 P006.2054;21281 P006.2074;21319 P006.2056;21287 P006.2075;21325 P006.2058;21438 P006.2076;21472 P006.2060"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.DegreeTransfer.Extensions.x4_254_1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04342 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (4573496363417749724989958577) 277298568799925181577403826176, degreeTerms% "04342 1;04346 -1;17060 -1;17171 -1;17326 -1;17397 -1;19203 -1;19271 -1;19732 -1;19816 -1;19204 -1;19272 -1;19733 -1;19817 -1;20886 -1;20904 -1;21031 -1;21054 -1;20209 -1;20287 -1;20468 -1;20564 -1;21171 -1;21203 -1;21280 -1;21318 -1;21172 -1;21204 -1;21281 -1;21319 -1;21393 -1;21410 -1;21438 -1;21472 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04346 P002.0836;17060 P006.2077;17171 P006.2031;17326 P006.2062;17397 P006.2032;19203 P006.2078;19271 P006.2035;19732 P006.2064;19816 P006.2036;19204 P006.2079;19272 P006.2039;19733 P006.2066;19817 P006.2040;20886 P006.2080;20904 P006.2043;21031 P006.2068;21054 P006.2044;20209 P006.2081;20287 P006.2047;20468 P006.2070;20564 P006.2048;21171 P006.2082;21203 P006.2051;21280 P006.2072;21318 P006.2052;21172 P006.2083;21204 P006.2055;21281 P006.2074;21319 P006.2056;21393 P006.2084;21410 P006.2059;21438 P006.2076;21472 P006.2060"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.DegreeTransfer.Extensions.x4_254_2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04342 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (10373263) 67108864, degreeTerms% "04342 1;04345 -1;17065 -1;17182 -1;17331 -1;17402 -1;19203 -1;19271 -1;19732 -1;19816 -1;19209 -1;19277 -1;19739 -1;19823 -1;20886 -1;20904 -1;21031 -1;21054 -1;20220 -1;20298 -1;20481 -1;20577 -1;21171 -1;21203 -1;21280 -1;21318 -1;21177 -1;21209 -1;21287 -1;21325 -1;21393 -1;21410 -1;21438 -1;21472 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04345 P002.0836;17065 P006.2086;17182 P006.2033;17331 P006.2063;17402 P006.2034;19203 P006.2078;19271 P006.2035;19732 P006.2064;19816 P006.2036;19209 P006.2087;19277 P006.2041;19739 P006.2067;19823 P006.2042;20886 P006.2080;20904 P006.2043;21031 P006.2068;21054 P006.2044;20220 P006.2088;20298 P006.2049;20481 P006.2071;20577 P006.2050;21171 P006.2082;21203 P006.2051;21280 P006.2072;21318 P006.2052;21177 P006.2089;21209 P006.2057;21287 P006.2075;21325 P006.2058;21393 P006.2084;21410 P006.2059;21438 P006.2076;21472 P006.2060"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.DegreeTransfer.Extensions.x4_254_3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04342 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (1457613) 67108864, degreeTerms% "04342 1;04344 -1;17067 -1;17184 -1;17334 -1;17404 -1;19204 -1;19272 -1;19733 -1;19817 -1;19209 -1;19277 -1;19739 -1;19823 -1;20886 -1;20904 -1;21031 -1;21054 -1;20222 -1;20300 -1;20483 -1;20579 -1;21172 -1;21204 -1;21281 -1;21319 -1;21177 -1;21209 -1;21287 -1;21325 -1;21393 -1;21410 -1;21438 -1;21472 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04344 P002.0836;17067 P006.2095;17184 P006.2037;17334 P006.2065;17404 P006.2038;19204 P006.2079;19272 P006.2039;19733 P006.2066;19817 P006.2040;19209 P006.2087;19277 P006.2041;19739 P006.2067;19823 P006.2042;20886 P006.2080;20904 P006.2043;21031 P006.2068;21054 P006.2044;20222 P006.2091;20300 P006.2053;20483 P006.2073;20579 P006.2054;21172 P006.2083;21204 P006.2055;21281 P006.2074;21319 P006.2056;21177 P006.2089;21209 P006.2057;21287 P006.2075;21325 P006.2058;21393 P006.2084;21410 P006.2059;21438 P006.2076;21472 P006.2060"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.DegreeTransfer.Extensions.x4_254_4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04342 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (7053075) 67108864, degreeTerms% "04342 1;04343 -1;17459 -1;17491 -1;17550 -1;17583 -1;20209 -1;20287 -1;20468 -1;20564 -1;20220 -1;20298 -1;20481 -1;20577 -1;21171 -1;21203 -1;21280 -1;21318 -1;20222 -1;20300 -1;20483 -1;20579 -1;21172 -1;21204 -1;21281 -1;21319 -1;21177 -1;21209 -1;21287 -1;21325 -1;21393 -1;21410 -1;21438 -1;21472 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04343 P002.0836;17459 P006.2090;17491 P006.2045;17550 P006.2069;17583 P006.2046;20209 P006.2081;20287 P006.2047;20468 P006.2070;20564 P006.2048;20220 P006.2088;20298 P006.2049;20481 P006.2071;20577 P006.2050;21171 P006.2082;21203 P006.2051;21280 P006.2072;21318 P006.2052;20222 P006.2091;20300 P006.2053;20483 P006.2073;20579 P006.2054;21172 P006.2083;21204 P006.2055;21281 P006.2074;21319 P006.2056;21177 P006.2089;21209 P006.2057;21287 P006.2075;21325 P006.2058;21393 P006.2084;21410 P006.2059;21438 P006.2076;21472 P006.2060"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.DegreeTransfer.Extensions.x4_254_5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04349 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (354969098155935490093929159086615537) 8096088876670429979786176401336434688, degreeTerms% "04349 1;04353 -1;16070 -1;16113 -1;17186 -3;17406 -3;19280 -3;19826 -3;20905 -1;21055 -1;17483 -1;17574 -1;20290 -3;20567 -3;21211 -3;21327 -3;21411 -1;21473 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04353 P002.0836;16070 P006.2029;16113 P006.2030;17186 P006.2031;17406 P006.2032;17186 P006.2033;17406 P006.2034;19280 P006.2035;19826 P006.2036;17186 P006.2037;17406 P006.2038;19280 P006.2039;19826 P006.2040;19280 P006.2041;19826 P006.2042;20905 P006.2043;21055 P006.2044;17483 P006.2045;17574 P006.2046;20290 P006.2047;20567 P006.2048;20290 P006.2049;20567 P006.2050;21211 P006.2051;21327 P006.2052;20290 P006.2053;20567 P006.2054;21211 P006.2055;21327 P006.2056;21211 P006.2057;21327 P006.2058;21411 P006.2059;21473 P006.2060"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.DegreeTransfer.Extensions.x4_254_0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04349 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1441547393899263389073440179465439729) 12144133315005644969679264602004652032, degreeTerms% "04349 1;04352 -1;16095 -1;16113 -1;17336 -3;17406 -3;19742 -3;19826 -3;21032 -1;21055 -1;17542 -1;17574 -1;20471 -3;20567 -3;21282 -3;21327 -3;21439 -1;21473 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04352 P002.0836;16095 P006.2061;16113 P006.2030;17336 P006.2062;17406 P006.2032;17336 P006.2063;17406 P006.2034;19742 P006.2064;19826 P006.2036;17336 P006.2065;17406 P006.2038;19742 P006.2066;19826 P006.2040;19742 P006.2067;19826 P006.2042;21032 P006.2068;21055 P006.2044;17542 P006.2069;17574 P006.2046;20471 P006.2070;20567 P006.2048;20471 P006.2071;20567 P006.2050;21282 P006.2072;21327 P006.2052;20471 P006.2073;20567 P006.2054;21282 P006.2074;21327 P006.2056;21282 P006.2096;21327 P006.2058;21439 P006.2076;21473 P006.2060"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.DegreeTransfer.Extensions.x4_254_1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04349 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-353240793669900454136728640965507879) 12144133315005644969679264602004652032, degreeTerms% "04349 1;04351 -1;17069 -1;17186 -1;17336 -1;17406 -1;19212 -2;19280 -2;19742 -2;19826 -2;20887 -1;20905 -1;21032 -1;21055 -1;20212 -1;20290 -1;20471 -1;20567 -1;21173 -2;21211 -2;21282 -2;21327 -2;21394 -1;21411 -1;21439 -1;21473 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04351 P006.2100;17069 P006.2077;17186 P006.2031;17336 P006.2062;17406 P006.2032;19212 P006.2078;19280 P006.2035;19742 P006.2064;19826 P006.2036;19212 P006.2079;19280 P006.2039;19742 P006.2066;19826 P006.2040;20887 P006.2080;20905 P006.2043;21032 P006.2068;21055 P006.2044;20212 P006.2081;20290 P006.2047;20471 P006.2070;20567 P006.2048;21173 P006.2082;21211 P006.2051;21282 P006.2072;21327 P006.2052;21173 P006.2083;21211 P006.2055;21282 P006.2074;21327 P006.2056;21394 P006.2084;21411 P006.2059;21439 P006.2076;21473 P006.2060"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.DegreeTransfer.Extensions.x4_254_2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-976009) 33554432, degreeTerms% "04349 1;04351 -1;17069 -1;17186 -1;17336 -1;17406 -1;19212 -2;19280 -2;19742 -2;19826 -2;20887 -1;20905 -1;21032 -1;21055 -1;20212 -1;20290 -1;20471 -1;20567 -1;21173 -2;21211 -2;21282 -2;21327 -2;21394 -1;21411 -1;21439 -1;21473 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows03088
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03104

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04349 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-976009) 33554432, degreeTerms% "04349 1;04351 -1;17069 -1;17186 -1;17336 -1;17406 -1;19212 -2;19280 -2;19742 -2;19826 -2;20887 -1;20905 -1;21032 -1;21055 -1;20212 -1;20290 -1;20471 -1;20567 -1;21173 -2;21211 -2;21282 -2;21327 -2;21394 -1;21411 -1;21439 -1;21473 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04351 P006.2100;17069 P006.2077;17186 P006.2031;17336 P006.2062;17406 P006.2032;19212 P006.2078;19280 P006.2035;19742 P006.2064;19826 P006.2036;19212 P006.2079;19280 P006.2039;19742 P006.2066;19826 P006.2040;20887 P006.2080;20905 P006.2043;21032 P006.2068;21055 P006.2044;20212 P006.2081;20290 P006.2047;20471 P006.2070;20567 P006.2048;21173 P006.2082;21211 P006.2051;21282 P006.2072;21327 P006.2052;21173 P006.2083;21211 P006.2055;21282 P006.2074;21327 P006.2056;21394 P006.2084;21411 P006.2059;21439 P006.2076;21473 P006.2060"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.DegreeTransfer.Extensions.x4_254_2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04349 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (492537781067700523430589640595588219) 48576533260022579878717058408018608128, degreeTerms% "04349 1;04350 -1;17452 -1;17483 -1;17542 -1;17574 -1;20212 -3;20290 -3;20471 -3;20567 -3;21173 -3;21211 -3;21282 -3;21327 -3;21394 -1;21411 -1;21439 -1;21473 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04350 P002.0836;17452 P006.2090;17483 P006.2045;17542 P006.2069;17574 P006.2046;20212 P006.2081;20290 P006.2047;20471 P006.2070;20567 P006.2048;20212 P006.2088;20290 P006.2049;20471 P006.2071;20567 P006.2050;21173 P006.2082;21211 P006.2051;21282 P006.2072;21327 P006.2052;20212 P006.2091;20290 P006.2053;20471 P006.2073;20567 P006.2054;21173 P006.2083;21211 P006.2055;21282 P006.2074;21327 P006.2056;21173 P006.2097;21211 P006.2057;21282 P006.2096;21327 P006.2058;21394 P006.2084;21411 P006.2059;21439 P006.2076;21473 P006.2060"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.DegreeTransfer.Extensions.x4_254_5 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04354 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (2193551) 33554432, degreeTerms% "04354 1;04359 -1;16072 -1;16114 -1;17187 -1;17407 -1;17188 -2;17408 -2;19281 -2;19828 -2;19282 -1;19829 -1;20907 -1;21058 -1;17486 -1;17577 -1;20292 -1;20570 -1;20293 -2;20571 -2;21214 -2;21331 -2;21215 -1;21332 -1;21413 -1;21474 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04359 P002.0836;16072 P006.2029;16114 P006.2030;17187 P006.2031;17407 P006.2032;17188 P006.2033;17408 P006.2034;19281 P006.2035;19828 P006.2036;17188 P006.2037;17408 P006.2038;19281 P006.2039;19828 P006.2040;19282 P006.2041;19829 P006.2042;20907 P006.2043;21058 P006.2044;17486 P006.2045;17577 P006.2046;20292 P006.2047;20570 P006.2048;20293 P006.2049;20571 P006.2050;21214 P006.2051;21331 P006.2052;20293 P006.2053;20571 P006.2054;21214 P006.2055;21331 P006.2056;21215 P006.2057;21332 P006.2058;21413 P006.2059;21474 P006.2060"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.DegreeTransfer.Extensions.x4_254_0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04354 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1622604311043478413995482664891) 10141204801825835211973625643008, degreeTerms% "04354 1;04358 -1;16094 -1;16114 -1;17337 -1;17407 -1;17339 -2;17408 -2;19744 -2;19828 -2;19745 -1;19829 -1;21034 -1;21058 -1;17545 -1;17577 -1;20474 -1;20570 -1;20475 -2;20571 -2;21285 -2;21331 -2;21286 -1;21332 -1;21440 -1;21474 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04358 P002.0836;16094 P006.2101;16114 P006.2030;17337 P006.2062;17407 P006.2032;17339 P006.2063;17408 P006.2034;19744 P006.2064;19828 P006.2036;17339 P006.2065;17408 P006.2038;19744 P006.2066;19828 P006.2040;19745 P006.2067;19829 P006.2042;21034 P006.2068;21058 P006.2044;17545 P006.2069;17577 P006.2046;20474 P006.2070;20570 P006.2048;20475 P006.2071;20571 P006.2050;21285 P006.2072;21331 P006.2052;20475 P006.2073;20571 P006.2054;21285 P006.2074;21331 P006.2056;21286 P006.2096;21332 P006.2058;21440 P006.2076;21474 P006.2060"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.DegreeTransfer.Extensions.x4_254_1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04354 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (3891940108084637622481107196842707) 15333501660360662840504121972228096, degreeTerms% "04354 1;04357 -1;17070 -1;17187 -1;17337 -1;17407 -1;19213 -2;19281 -2;19744 -2;19828 -2;20888 -1;20907 -1;21034 -1;21058 -1;20214 -1;20292 -1;20474 -1;20570 -1;21175 -2;21214 -2;21285 -2;21331 -2;21396 -1;21413 -1;21440 -1;21474 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04357 P002.0836;17070 P006.2077;17187 P006.2031;17337 P006.2062;17407 P006.2032;19213 P006.2078;19281 P006.2035;19744 P006.2064;19828 P006.2036;19213 P006.2079;19281 P006.2039;19744 P006.2066;19828 P006.2040;20888 P006.2080;20907 P006.2043;21034 P006.2068;21058 P006.2044;20214 P006.2081;20292 P006.2047;20474 P006.2070;20570 P006.2048;21175 P006.2082;21214 P006.2051;21285 P006.2072;21331 P006.2052;21175 P006.2083;21214 P006.2055;21285 P006.2074;21331 P006.2056;21396 P006.2084;21413 P006.2059;21440 P006.2076;21474 P006.2060"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.DegreeTransfer.Extensions.x4_254_2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04354 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (4977937) 67108864, degreeTerms% "04354 1;04356 -1;17071 -1;17188 -1;17339 -1;17408 -1;19213 -1;19281 -1;19744 -1;19828 -1;19214 -1;19282 -1;19745 -1;19829 -1;20888 -1;20907 -1;21034 -1;21058 -1;20215 -1;20293 -1;20475 -1;20571 -1;21175 -1;21214 -1;21285 -1;21331 -1;21176 -1;21215 -1;21286 -1;21332 -1;21396 -1;21413 -1;21440 -1;21474 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04356 P006.2085;17071 P006.2086;17188 P006.2033;17339 P006.2063;17408 P006.2034;19213 P006.2078;19281 P006.2035;19744 P006.2064;19828 P006.2036;19214 P006.2087;19282 P006.2041;19745 P006.2067;19829 P006.2042;20888 P006.2080;20907 P006.2043;21034 P006.2068;21058 P006.2044;20215 P006.2088;20293 P006.2049;20475 P006.2071;20571 P006.2050;21175 P006.2082;21214 P006.2051;21285 P006.2072;21331 P006.2052;21176 P006.2097;21215 P006.2057;21286 P006.2096;21332 P006.2058;21396 P006.2084;21413 P006.2059;21440 P006.2076;21474 P006.2060"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.DegreeTransfer.Extensions.x4_254_3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (4977937) 67108864, degreeTerms% "04354 1;04356 -1;17071 -1;17188 -1;17339 -1;17408 -1;19213 -1;19281 -1;19744 -1;19828 -1;19214 -1;19282 -1;19745 -1;19829 -1;20888 -1;20907 -1;21034 -1;21058 -1;20215 -1;20293 -1;20475 -1;20571 -1;21175 -1;21214 -1;21285 -1;21331 -1;21176 -1;21215 -1;21286 -1;21332 -1;21396 -1;21413 -1;21440 -1;21474 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04354 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (432088541713031138448267079304849) 7666750830180331420252060986114048, degreeTerms% "04354 1;04355 -1;17454 -1;17486 -1;17545 -1;17577 -1;20214 -1;20292 -1;20474 -1;20570 -1;20215 -2;20293 -2;20475 -2;20571 -2;21175 -2;21214 -2;21285 -2;21331 -2;21176 -1;21215 -1;21286 -1;21332 -1;21396 -1;21413 -1;21440 -1;21474 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04355 P002.0836;17454 P006.2090;17486 P006.2045;17545 P006.2069;17577 P006.2046;20214 P006.2081;20292 P006.2047;20474 P006.2070;20570 P006.2048;20215 P006.2088;20293 P006.2049;20475 P006.2071;20571 P006.2050;21175 P006.2082;21214 P006.2051;21285 P006.2072;21331 P006.2052;20215 P006.2091;20293 P006.2053;20475 P006.2073;20571 P006.2054;21175 P006.2083;21214 P006.2055;21285 P006.2074;21331 P006.2056;21176 P006.2097;21215 P006.2057;21286 P006.2096;21332 P006.2058;21396 P006.2084;21413 P006.2059;21440 P006.2076;21474 P006.2060"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.DegreeTransfer.Extensions.x4_254_5 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01701 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2066049) 33554432, degreeTerms% "01701 1;01704 -1;04365 -1;04451 -1;07827 -1;08071 -1;07847 -2;08111 -2;11202 -2;11530 -2;11235 -1;11581 -1;11826 -1;11885 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01704 P002.0709;04365 P002.0852;04451 P002.0837;07827 P002.0853;08071 P002.0839;07847 P002.0854;08111 P002.0841;11202 P002.0855;11530 P002.0843;07847 P002.0856;08111 P002.0845;11202 P002.0857;11530 P002.0847;11235 P002.0858;11581 P002.0849;11826 P006.2102;11885 P002.0851"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01701 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (1526227) 67108864, degreeTerms% "01701 1;01708 -1;04322 -1;04451 -1;07715 -1;08071 -1;07786 -2;08111 -2;11120 -2;11530 -2;11174 -1;11581 -1;11790 -1;11885 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01708 P002.0709;04322 P002.0836;04451 P002.0837;07715 P002.0838;08071 P002.0839;07786 P002.0840;08111 P002.0841;11120 P002.0842;11530 P002.0843;07786 P002.0844;08111 P002.0845;11120 P002.0846;11530 P002.0847;11174 P002.0848;11581 P002.0849;11790 P002.0850;11885 P002.0851"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01701 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (166887) 33554432, degreeTerms% "01701 1;01703 -1;07411 -1;07827 -1;07715 -1;08071 -1;10931 -2;11202 -2;11120 -2;11530 -2;11762 -1;11826 -1;11790 -1;11885 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01703 P002.0709;07411 P002.0860;07715 P002.0838;07827 P002.0853;08071 P002.0839;10931 P002.0870;11120 P002.0842;11202 P002.0855;11530 P002.0843;10931 P002.0871;11120 P002.0846;11202 P002.0857;11530 P002.0847;11762 P006.2103;11790 P002.0850;11826 P006.2102;11885 P002.0851"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01701 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (910283) 67108864, degreeTerms% "01701 1;01702 -1;07443 -1;07847 -1;07786 -1;08111 -1;10931 -1;11202 -1;11120 -1;11530 -1;10960 -1;11235 -1;11174 -1;11581 -1;11762 -1;11826 -1;11790 -1;11885 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01702 P002.0763;07443 P002.0864;07786 P002.0840;07847 P002.0854;08111 P002.0841;10931 P002.0870;11120 P002.0842;11202 P002.0855;11530 P002.0843;10960 P002.0865;11174 P002.0848;11235 P002.0858;11581 P002.0849;11762 P006.2103;11790 P002.0850;11826 P006.2102;11885 P002.0851"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (910283) 67108864, degreeTerms% "01701 1;01702 -1;07443 -1;07847 -1;07786 -1;08111 -1;10931 -1;11202 -1;11120 -1;11530 -1;10960 -1;11235 -1;11174 -1;11581 -1;11762 -1;11826 -1;11790 -1;11885 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04360 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-10960866437855962668275733475) 10141204801825835211973625643008, degreeTerms% "04360 1;04365 -1;16073 -1;16115 -1;17190 -1;17410 -1;17193 -2;17414 -2;19284 -2;19835 -2;19289 -1;19840 -1;20912 -1;21066 -1;17493 -1;17588 -1;20303 -1;20587 -1;20307 -2;20591 -2;21225 -2;21347 -2;21228 -1;21350 -1;21414 -1;21475 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04365 P002.0836;16073 P006.2029;16115 P006.2030;17190 P006.2031;17410 P006.2032;17193 P006.2033;17414 P006.2034;19284 P006.2035;19835 P006.2036;17193 P006.2037;17414 P006.2038;19284 P006.2039;19835 P006.2040;19289 P006.2041;19840 P006.2042;20912 P006.2043;21066 P006.2044;17493 P006.2045;17588 P006.2046;20303 P006.2047;20587 P006.2048;20307 P006.2049;20591 P006.2050;21225 P006.2051;21347 P006.2052;20307 P006.2053;20591 P006.2054;21225 P006.2055;21347 P006.2056;21228 P006.2057;21350 P006.2058;21414 P006.2059;21475 P006.2060"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.DegreeTransfer.Extensions.x4_254_0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04360 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-395697) 8388608, degreeTerms% "04360 1;04364 -1;16089 -1;16115 -1;17341 -1;17410 -1;17348 -2;17414 -2;19751 -2;19835 -2;19756 -1;19840 -1;21037 -1;21066 -1;17547 -1;17588 -1;20491 -1;20587 -1;20495 -2;20591 -2;21292 -2;21347 -2;21298 -1;21350 -1;21441 -1;21475 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04364 P002.0836;16089 P006.2101;16115 P006.2030;17341 P006.2062;17410 P006.2032;17348 P006.2063;17414 P006.2034;19751 P006.2064;19835 P006.2036;17348 P006.2065;17414 P006.2038;19751 P006.2066;19835 P006.2040;19756 P006.2067;19840 P006.2042;21037 P006.2068;21066 P006.2044;17547 P006.2104;17588 P006.2046;20491 P006.2070;20587 P006.2048;20495 P006.2071;20591 P006.2050;21292 P006.2072;21347 P006.2052;20495 P006.2073;20591 P006.2054;21292 P006.2074;21347 P006.2056;21298 P006.2096;21350 P006.2058;21441 P006.2076;21475 P006.2060"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.DegreeTransfer.Extensions.x4_254_1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04360 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (1671067) 67108864, degreeTerms% "04360 1;04363 -1;17073 -1;17190 -1;17341 -1;17410 -1;19216 -2;19284 -2;19751 -2;19835 -2;20889 -1;20912 -1;21037 -1;21066 -1;20225 -1;20303 -1;20491 -1;20587 -1;21179 -2;21225 -2;21292 -2;21347 -2;21397 -1;21414 -1;21441 -1;21475 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04363 P002.0836;17073 P006.2077;17190 P006.2031;17341 P006.2062;17410 P006.2032;19216 P006.2078;19284 P006.2035;19751 P006.2064;19835 P006.2036;19216 P006.2079;19284 P006.2039;19751 P006.2066;19835 P006.2040;20889 P006.2080;20912 P006.2043;21037 P006.2068;21066 P006.2044;20225 P006.2081;20303 P006.2047;20491 P006.2070;20587 P006.2048;21179 P006.2082;21225 P006.2051;21292 P006.2072;21347 P006.2052;21179 P006.2083;21225 P006.2055;21292 P006.2074;21347 P006.2056;21397 P006.2084;21414 P006.2059;21441 P006.2076;21475 P006.2060"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.DegreeTransfer.Extensions.x4_254_2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03104
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03120

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04360 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (30137) 524288, degreeTerms% "04360 1;04362 -1;17076 -1;17193 -1;17348 -1;17414 -1;19216 -1;19284 -1;19751 -1;19835 -1;19221 -1;19289 -1;19756 -1;19840 -1;20889 -1;20912 -1;21037 -1;21066 -1;20229 -1;20307 -1;20495 -1;20591 -1;21179 -1;21225 -1;21292 -1;21347 -1;21185 -1;21228 -1;21298 -1;21350 -1;21397 -1;21414 -1;21441 -1;21475 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04362 P006.2085;17076 P006.2086;17193 P006.2033;17348 P006.2063;17414 P006.2034;19216 P006.2078;19284 P006.2035;19751 P006.2064;19835 P006.2036;19221 P006.2087;19289 P006.2041;19756 P006.2067;19840 P006.2042;20889 P006.2080;20912 P006.2043;21037 P006.2068;21066 P006.2044;20229 P006.2088;20307 P006.2049;20495 P006.2071;20591 P006.2050;21179 P006.2082;21225 P006.2051;21292 P006.2072;21347 P006.2052;21185 P006.2097;21228 P006.2057;21298 P006.2096;21350 P006.2058;21397 P006.2084;21414 P006.2059;21441 P006.2076;21475 P006.2060"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.DegreeTransfer.Extensions.x4_254_3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (30137) 524288, degreeTerms% "04360 1;04362 -1;17076 -1;17193 -1;17348 -1;17414 -1;19216 -1;19284 -1;19751 -1;19835 -1;19221 -1;19289 -1;19756 -1;19840 -1;20889 -1;20912 -1;21037 -1;21066 -1;20229 -1;20307 -1;20495 -1;20591 -1;21179 -1;21225 -1;21292 -1;21347 -1;21185 -1;21228 -1;21298 -1;21350 -1;21397 -1;21414 -1;21441 -1;21475 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04360 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-6476239) 67108864, degreeTerms% "04360 1;04361 -1;17461 -1;17493 -1;17547 -1;17588 -1;20225 -1;20303 -1;20491 -1;20587 -1;20229 -2;20307 -2;20495 -2;20591 -2;21179 -2;21225 -2;21292 -2;21347 -2;21185 -1;21228 -1;21298 -1;21350 -1;21397 -1;21414 -1;21441 -1;21475 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04361 P002.0836;17461 P006.2090;17493 P006.2045;17547 P006.2104;17588 P006.2046;20225 P006.2081;20303 P006.2047;20491 P006.2070;20587 P006.2048;20229 P006.2088;20307 P006.2049;20495 P006.2071;20591 P006.2050;21179 P006.2082;21225 P006.2051;21292 P006.2072;21347 P006.2052;20229 P006.2091;20307 P006.2053;20495 P006.2073;20591 P006.2054;21179 P006.2083;21225 P006.2055;21292 P006.2074;21347 P006.2056;21185 P006.2097;21228 P006.2057;21298 P006.2096;21350 P006.2058;21397 P006.2084;21414 P006.2059;21441 P006.2076;21475 P006.2060"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.DegreeTransfer.Extensions.x4_254_5 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01717 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (911723) 67108864, degreeTerms% "01717 1;01720 -1;04371 -1;04456 -1;07834 -2;08083 -2;11208 -1;11536 -1;07853 -1;08116 -1;11215 -2;11543 -2;11831 -1;11891 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01720 P002.0709;04371 P002.0852;04456 P002.0837;07834 P002.0853;08083 P002.0839;07834 P002.0854;08083 P002.0841;11208 P002.0855;11536 P002.0843;07853 P002.0856;08116 P002.0845;11215 P002.0857;11543 P002.0847;11215 P002.0858;11543 P002.0849;11831 P006.2102;11891 P002.0851"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01717 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-3144265) 67108864, degreeTerms% "01717 1;01724 -1;04328 -1;04456 -1;07728 -2;08083 -2;11126 -1;11536 -1;07792 -1;08116 -1;11133 -2;11543 -2;11796 -1;11891 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01724 P002.0709;04328 P002.0836;04456 P002.0837;07728 P002.0838;08083 P002.0839;07728 P002.0840;08083 P002.0841;11126 P002.0842;11536 P002.0843;07792 P002.0844;08116 P002.0845;11133 P002.0846;11543 P002.0847;11133 P002.0848;11543 P002.0849;11796 P002.0850;11891 P002.0851"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01717 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (2782809) 67108864, degreeTerms% "01717 1;01719 -1;07418 -1;07834 -1;07728 -1;08083 -1;10937 -1;11208 -1;11126 -1;11536 -1;10944 -1;11215 -1;11133 -1;11543 -1;11767 -1;11831 -1;11796 -1;11891 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01719 P002.0866;07418 P002.0860;07728 P002.0838;07834 P002.0853;08083 P002.0839;10937 P002.0861;11126 P002.0842;11208 P002.0855;11536 P002.0843;10944 P002.0862;11133 P002.0846;11215 P002.0857;11543 P002.0847;11767 P006.2105;11796 P002.0850;11831 P006.2102;11891 P002.0851"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (2782809) 67108864, degreeTerms% "01717 1;01719 -1;07418 -1;07834 -1;07728 -1;08083 -1;10937 -1;11208 -1;11126 -1;11536 -1;10944 -1;11215 -1;11133 -1;11543 -1;11767 -1;11831 -1;11796 -1;11891 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01717 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (713137) 33554432, degreeTerms% "01717 1;01718 -1;07449 -1;07853 -1;07792 -1;08116 -1;10944 -2;11215 -2;11133 -2;11543 -2;11767 -1;11831 -1;11796 -1;11891 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01718 P002.0709;07449 P002.0868;07792 P002.0844;07853 P002.0856;08116 P002.0845;10944 P002.0862;11133 P002.0846;11215 P002.0857;11543 P002.0847;10944 P002.0865;11133 P002.0848;11215 P002.0858;11543 P002.0849;11767 P006.2105;11796 P002.0850;11831 P006.2102;11891 P002.0851"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04366 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (159408584671432643575097866852941349) 6928187166872959493434445777785061376, degreeTerms% "04366 1;04371 -1;16074 -1;16116 -1;17191 -2;17412 -2;19285 -1;19836 -1;17194 -1;17415 -1;19286 -2;19837 -2;20913 -1;21067 -1;17494 -1;17589 -1;20304 -2;20588 -2;21226 -1;21348 -1;20308 -1;20592 -1;21227 -2;21349 -2;21415 -1;21476 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04371 P002.0836;16074 P006.2029;16116 P006.2030;17191 P006.2031;17412 P006.2032;17191 P006.2033;17412 P006.2034;19285 P006.2035;19836 P006.2036;17194 P006.2037;17415 P006.2038;19286 P006.2039;19837 P006.2040;19286 P006.2041;19837 P006.2042;20913 P006.2043;21067 P006.2044;17494 P006.2045;17589 P006.2046;20304 P006.2047;20588 P006.2048;20304 P006.2049;20588 P006.2050;21226 P006.2051;21348 P006.2052;20308 P006.2053;20592 P006.2054;21227 P006.2055;21349 P006.2056;21227 P006.2057;21349 P006.2058;21415 P006.2059;21476 P006.2060"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.DegreeTransfer.Extensions.x4_254_0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04366 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-672245) 8388608, degreeTerms% "04366 1;04370 -1;16090 -1;16116 -1;17343 -2;17412 -2;19752 -1;19836 -1;17349 -1;17415 -1;19753 -2;19837 -2;21038 -1;21067 -1;17548 -1;17589 -1;20492 -2;20588 -2;21293 -1;21348 -1;20496 -1;20592 -1;21294 -2;21349 -2;21442 -1;21476 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04370 P002.0836;16090 P006.2101;16116 P006.2030;17343 P006.2062;17412 P006.2032;17343 P006.2063;17412 P006.2034;19752 P006.2064;19836 P006.2036;17349 P006.2065;17415 P006.2038;19753 P006.2066;19837 P006.2040;19753 P006.2067;19837 P006.2042;21038 P006.2068;21067 P006.2044;17548 P006.2104;17589 P006.2046;20492 P006.2070;20588 P006.2048;20492 P006.2071;20588 P006.2050;21293 P006.2072;21348 P006.2052;20496 P006.2073;20592 P006.2054;21294 P006.2074;21349 P006.2056;21294 P006.2096;21349 P006.2058;21442 P006.2076;21476 P006.2060"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.DegreeTransfer.Extensions.x4_254_1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04366 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (1515207779562611606965919134529674783) 13856374333745918986868891555570122752, degreeTerms% "04366 1;04369 -1;17074 -1;17191 -1;17343 -1;17412 -1;19217 -1;19285 -1;19752 -1;19836 -1;19218 -1;19286 -1;19753 -1;19837 -1;20890 -1;20913 -1;21038 -1;21067 -1;20226 -1;20304 -1;20492 -1;20588 -1;21180 -1;21226 -1;21293 -1;21348 -1;21181 -1;21227 -1;21294 -1;21349 -1;21398 -1;21415 -1;21442 -1;21476 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04369 P006.2093;17074 P006.2077;17191 P006.2031;17343 P006.2062;17412 P006.2032;19217 P006.2078;19285 P006.2035;19752 P006.2064;19836 P006.2036;19218 P006.2079;19286 P006.2039;19753 P006.2066;19837 P006.2040;20890 P006.2080;20913 P006.2043;21038 P006.2068;21067 P006.2044;20226 P006.2081;20304 P006.2047;20492 P006.2070;20588 P006.2048;21180 P006.2082;21226 P006.2051;21293 P006.2072;21348 P006.2052;21181 P006.2083;21227 P006.2055;21294 P006.2074;21349 P006.2056;21398 P006.2084;21415 P006.2059;21442 P006.2076;21476 P006.2060"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.DegreeTransfer.Extensions.x4_254_2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (7338423) 67108864, degreeTerms% "04366 1;04369 -1;17074 -1;17191 -1;17343 -1;17412 -1;19217 -1;19285 -1;19752 -1;19836 -1;19218 -1;19286 -1;19753 -1;19837 -1;20890 -1;20913 -1;21038 -1;21067 -1;20226 -1;20304 -1;20492 -1;20588 -1;21180 -1;21226 -1;21293 -1;21348 -1;21181 -1;21227 -1;21294 -1;21349 -1;21398 -1;21415 -1;21442 -1;21476 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04366 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (1317119) 33554432, degreeTerms% "04366 1;04368 -1;17077 -1;17194 -1;17349 -1;17415 -1;19218 -2;19286 -2;19753 -2;19837 -2;20890 -1;20913 -1;21038 -1;21067 -1;20230 -1;20308 -1;20496 -1;20592 -1;21181 -2;21227 -2;21294 -2;21349 -2;21398 -1;21415 -1;21442 -1;21476 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04368 P002.0836;17077 P006.2095;17194 P006.2037;17349 P006.2065;17415 P006.2038;19218 P006.2079;19286 P006.2039;19753 P006.2066;19837 P006.2040;19218 P006.2087;19286 P006.2041;19753 P006.2067;19837 P006.2042;20890 P006.2080;20913 P006.2043;21038 P006.2068;21067 P006.2044;20230 P006.2091;20308 P006.2053;20496 P006.2073;20592 P006.2054;21181 P006.2083;21227 P006.2055;21294 P006.2074;21349 P006.2056;21181 P006.2097;21227 P006.2057;21294 P006.2096;21349 P006.2058;21398 P006.2084;21415 P006.2059;21442 P006.2076;21476 P006.2060"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.DegreeTransfer.Extensions.x4_254_4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04366 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-634319966166968333419605503149252541) 13856374333745918986868891555570122752, degreeTerms% "04366 1;04367 -1;17462 -1;17494 -1;17548 -1;17589 -1;20226 -2;20304 -2;20492 -2;20588 -2;21180 -1;21226 -1;21293 -1;21348 -1;20230 -1;20308 -1;20496 -1;20592 -1;21181 -2;21227 -2;21294 -2;21349 -2;21398 -1;21415 -1;21442 -1;21476 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04367 P002.0836;17462 P006.2090;17494 P006.2045;17548 P006.2104;17589 P006.2046;20226 P006.2081;20304 P006.2047;20492 P006.2070;20588 P006.2048;20226 P006.2088;20304 P006.2049;20492 P006.2071;20588 P006.2050;21180 P006.2082;21226 P006.2051;21293 P006.2072;21348 P006.2052;20230 P006.2091;20308 P006.2053;20496 P006.2073;20592 P006.2054;21181 P006.2083;21227 P006.2055;21294 P006.2074;21349 P006.2056;21181 P006.2097;21227 P006.2057;21294 P006.2096;21349 P006.2058;21398 P006.2084;21415 P006.2059;21442 P006.2076;21476 P006.2060"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.DegreeTransfer.Extensions.x4_254_5 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01755 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1177961) 67108864, degreeTerms% "01755 1;01757 -1;04376 -1;04468 -1;07872 -3;08140 -3;11261 -3;11610 -3;11836 -1;11907 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01757 P002.0769;04376 P002.0905;04468 P002.0881;07872 P002.0898;08140 P002.0883;07872 P002.0906;08140 P002.0885;11261 P002.0900;11610 P002.0887;07872 P002.0907;08140 P002.0889;11261 P002.0902;11610 P002.0891;11261 P002.0908;11610 P002.0893;11836 P002.0904;11907 P002.0895"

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
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01755 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-223055) 33554432, degreeTerms% "01755 1;01758 -1;04375 -1;04468 -1;07871 -3;08140 -3;11260 -3;11610 -3;11835 -1;11907 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01758 P002.0769;04375 P002.0880;04468 P002.0881;07871 P002.0882;08140 P002.0883;07871 P002.0884;08140 P002.0885;11260 P002.0886;11610 P002.0887;07871 P002.0888;08140 P002.0889;11260 P002.0890;11610 P002.0891;11260 P002.0892;11610 P002.0893;11835 P002.0894;11907 P002.0895"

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

end EN.Certificate.ReplayDegreeRows.Rows03120
end
