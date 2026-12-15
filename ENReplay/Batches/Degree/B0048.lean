module
meta import ENReplay.KernelRfl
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
public import ENReplay.DegreeTransfer.More
public import ENReplay.DegreeTransfer.R000
public import EN.Certificate.ReplayMaskMoves
public import EN.Certificate.ReplayCompact.Counts6Part008
public import EN.Certificate.ReplayPreparedTargets
public import EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import ENReplay.DegreeTransfer.P001
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import ENReplay.Keys.P002
public import ENReplay.Keys.P003
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.DegreeTransfer.P003
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCompact.Counts2Part000
public import ENReplay.Keys.P001

@[expose] public section

/- ENReplay.Batches.Degree.B0048 -/
section
/- ENReplay.Batches.Degree.B0048 -/
section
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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.exactTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.exactTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.exactTerms
  checked_eq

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
  apply DegreeReuse.exactTerms
  checked_eq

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
  apply DegreeReuse.exactTerms
  checked_eq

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
  apply DegreeReuse.exactTerms
  checked_eq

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
  apply DegreeReuse.exactTerms
  checked_eq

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
  apply DegreeReuse.exactTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.exactTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.exactTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.exactTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
end

/- ENReplay.Batches.Degree.B0049 -/
section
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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.exactTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.exactTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.exactTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.exactTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.exactTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.exactTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.exactTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.exactTerms
  checked_eq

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
end

/- ENReplay.Batches.Degree.B0050 -/
section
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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.exactTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.exactTerms
  checked_eq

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
  apply DegreeReuse.exactTerms
  checked_eq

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
  apply DegreeReuse.exactTerms
  checked_eq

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
  apply DegreeReuse.exactTerms
  checked_eq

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
  apply DegreeReuse.exactTerms
  checked_eq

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
  apply DegreeReuse.exactTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.exactTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.exactTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.exactTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
end

/- ENReplay.Batches.Degree.B0051 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows03264

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨510, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04453 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-555899599536561643816638615900859657) 6928187166872959493434445777785061376, degreeTerms% "04453 1;04456 -1;16116 -1;16131 -1;17586 -2;17625 -2;20711 -1;20765 -1;17589 -2;17631 -2;20712 -4;20766 -4;21435 -2;21485 -2;20716 -1;20773 -1;21436 -2;21486 -2;21536 -1;21547 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04456 P002.0837;16116 R000.0039;16131 R000.0008;17586 R000.0040;17625 R000.0010;17586 R000.0041;17625 R000.0012;20711 R000.0042;20765 R000.0014;17589 R000.0043;17631 R000.0016;20712 R000.0044;20766 R000.0018;20712 R000.0045;20766 R000.0020;21435 R000.0046;21485 R000.0022;17589 R000.0047;17631 R000.0024;20712 R000.0048;20766 R000.0026;20712 R000.0049;20766 R000.0028;21435 R000.0050;21485 R000.0030;20716 R000.0051;20773 R000.0032;21436 R000.0052;21486 R000.0034;21436 R000.0053;21486 R000.0036;21536 R000.0054;21547 R000.0038"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.DegreeTransfer.More.x4_510_1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨510, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04453 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-18958460923526141126419629203748685) 1732046791718239873358611444446265344, degreeTerms% "04453 1;04455 -1;17517 -1;17570 -1;17586 -1;17625 -1;20657 -1;20697 -1;20711 -1;20765 -1;20658 -2;20698 -2;20712 -2;20766 -2;21387 -2;21423 -2;21435 -2;21485 -2;21388 -1;21424 -1;21436 -1;21486 -1;21523 -1;21530 -1;21536 -1;21547 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04455 R000.0068;17517 R000.0055;17570 R000.0009;17586 R000.0040;17625 R000.0010;20657 R000.0056;20697 R000.0013;20711 R000.0042;20765 R000.0014;20658 R000.0057;20698 R000.0017;20712 R000.0044;20766 R000.0018;21387 R000.0058;21423 R000.0021;21435 R000.0046;21485 R000.0022;20658 R000.0059;20698 R000.0025;20712 R000.0048;20766 R000.0026;21387 R000.0060;21423 R000.0029;21435 R000.0050;21485 R000.0030;21388 R000.0061;21424 R000.0033;21436 R000.0052;21486 R000.0034;21523 R000.0062;21530 R000.0037;21536 R000.0054;21547 R000.0038"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.DegreeTransfer.More.x4_510_2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-91819) 8388608, degreeTerms% "04453 1;04455 -1;17517 -1;17570 -1;17586 -1;17625 -1;20657 -1;20697 -1;20711 -1;20765 -1;20658 -2;20698 -2;20712 -2;20766 -2;21387 -2;21423 -2;21435 -2;21485 -2;21388 -1;21424 -1;21436 -1;21486 -1;21523 -1;21530 -1;21536 -1;21547 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨510, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04453 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-274017966174042606519759083116508203) 3464093583436479746717222888892530688, degreeTerms% "04453 1;04454 -1;17522 -1;17580 -1;17589 -1;17631 -1;20658 -2;20698 -2;20712 -2;20766 -2;21387 -1;21423 -1;21435 -1;21485 -1;20665 -1;20705 -1;20716 -1;20773 -1;21388 -2;21424 -2;21436 -2;21486 -2;21523 -1;21530 -1;21536 -1;21547 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04454 R000.0069;17522 R000.0070;17580 R000.0015;17589 R000.0043;17631 R000.0016;20658 R000.0057;20698 R000.0017;20712 R000.0044;20766 R000.0018;20658 R000.0065;20698 R000.0019;20712 R000.0045;20766 R000.0020;21387 R000.0058;21423 R000.0021;21435 R000.0046;21485 R000.0022;20665 R000.0071;20705 R000.0031;20716 R000.0051;20773 R000.0032;21388 R000.0061;21424 R000.0033;21436 R000.0052;21486 R000.0034;21388 R000.0067;21424 R000.0035;21436 R000.0053;21486 R000.0036;21523 R000.0062;21530 R000.0037;21536 R000.0054;21547 R000.0038"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.DegreeTransfer.More.x4_510_4 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-5308469) 67108864, degreeTerms% "04453 1;04454 -1;17522 -1;17580 -1;17589 -1;17631 -1;20658 -2;20698 -2;20712 -2;20766 -2;21387 -1;21423 -1;21435 -1;21485 -1;20665 -1;20705 -1;20716 -1;20773 -1;21388 -2;21424 -2;21436 -2;21486 -2;21523 -1;21530 -1;21536 -1;21547 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨510, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04458 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-230507950761100411543398880161) 20282409603651670423947251286016, degreeTerms% "04458 1;04461 -1;16111 -1;16132 -1;17571 -1;17626 -1;17582 -3;17632 -3;20699 -3;20767 -3;20707 -3;20774 -3;21425 -3;21487 -3;21432 -1;21493 -1;21533 -1;21548 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04461 R000.0072;16111 R000.0007;16132 R000.0008;17571 R000.0009;17626 R000.0010;17582 R000.0011;17632 R000.0012;20699 R000.0013;20767 R000.0014;17582 R000.0015;17632 R000.0016;20699 R000.0017;20767 R000.0018;20707 R000.0019;20774 R000.0020;21425 R000.0021;21487 R000.0022;17582 R000.0023;17632 R000.0024;20699 R000.0025;20767 R000.0026;20707 R000.0027;20774 R000.0028;21425 R000.0029;21487 R000.0030;20707 R000.0031;20774 R000.0032;21425 R000.0033;21487 R000.0034;21432 R000.0035;21493 R000.0036;21533 R000.0037;21548 R000.0038"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.DegreeTransfer.More.x4_510_0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-762687) 67108864, degreeTerms% "04458 1;04461 -1;16111 -1;16132 -1;17571 -1;17626 -1;17582 -3;17632 -3;20699 -3;20767 -3;20707 -3;20774 -3;21425 -3;21487 -3;21432 -1;21493 -1;21533 -1;21548 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨510, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04458 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-69799196282976762849171300572591117) 6928187166872959493434445777785061376, degreeTerms% "04458 1;04460 -1;17518 -1;17571 -2;17626 -1;20659 -3;20699 -6;20767 -3;21389 -3;21425 -6;21487 -3;21524 -1;21533 -2;21548 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04460 P002.0837;17518 R000.0055;17571 R000.0009;17571 R000.0040;17626 R000.0010;20659 R000.0056;20699 R000.0013;20699 R000.0042;20767 R000.0014;20659 R000.0057;20699 R000.0017;20699 R000.0044;20767 R000.0018;21389 R000.0058;21425 R000.0021;21425 R000.0046;21487 R000.0022;20659 R000.0059;20699 R000.0025;20699 R000.0048;20767 R000.0026;21389 R000.0060;21425 R000.0029;21425 R000.0050;21487 R000.0030;21389 R000.0061;21425 R000.0033;21425 R000.0052;21487 R000.0034;21524 R000.0062;21533 R000.0037;21533 R000.0054;21548 R000.0038"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.DegreeTransfer.More.x4_510_2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨510, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04458 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-9058504521038059972818889712375579) 659827349225996142231851978836672512, degreeTerms% "04458 1;04459 -1;17523 -1;17582 -2;17632 -1;20659 -1;20699 -2;20767 -1;20666 -2;20707 -4;20774 -2;21389 -2;21425 -4;21487 -2;21395 -1;21432 -2;21493 -1;21524 -1;21533 -2;21548 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04459 R000.0063;17523 R000.0064;17582 R000.0011;17582 R000.0041;17632 R000.0012;20659 R000.0056;20699 R000.0013;20699 R000.0042;20767 R000.0014;20666 R000.0065;20707 R000.0019;20707 R000.0045;20774 R000.0020;21389 R000.0058;21425 R000.0021;21425 R000.0046;21487 R000.0022;20666 R000.0066;20707 R000.0027;20707 R000.0049;20774 R000.0028;21389 R000.0060;21425 R000.0029;21425 R000.0050;21487 R000.0030;21395 R000.0067;21432 R000.0035;21432 R000.0053;21493 R000.0036;21524 R000.0062;21533 R000.0037;21533 R000.0054;21548 R000.0038"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.DegreeTransfer.More.x4_510_3 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-921309) 67108864, degreeTerms% "04458 1;04459 -1;17523 -1;17582 -2;17632 -1;20659 -1;20699 -2;20767 -1;20666 -2;20707 -4;20774 -2;21389 -2;21425 -4;21487 -2;21395 -1;21432 -2;21493 -1;21524 -1;21533 -2;21548 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def row10 : WeightedRow := ⟨mkRat (-921309) 67108864, degreeTerms% "04458 1;04459 -1;17523 -1;17582 -2;17632 -1;20659 -1;20699 -2;20767 -1;20666 -2;20707 -4;20774 -2;21389 -2;21425 -4;21487 -2;21395 -1;21432 -2;21493 -1;21524 -1;21533 -2;21548 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨510, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04462 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (487238171330262858640171784793) 20282409603651670423947251286016, degreeTerms% "04462 1;04465 -1;16112 -1;16133 -1;17572 -1;17628 -2;17581 -1;20700 -1;20768 -1;17583 -2;17633 -2;20701 -2;20769 -4;20706 -2;21426 -2;21488 -2;20708 -1;20775 -1;21427 -1;21489 -2;21431 -1;21534 -1;21549 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04465 R000.0073;16112 R000.0007;16133 R000.0008;17572 R000.0009;17628 R000.0010;17581 R000.0011;17628 R000.0074;20700 R000.0013;20768 R000.0014;17583 R000.0015;17633 R000.0016;20701 R000.0017;20769 R000.0018;20706 R000.0019;20769 R000.0075;21426 R000.0021;21488 R000.0022;17583 R000.0023;17633 R000.0024;20701 R000.0025;20769 R000.0026;20706 R000.0027;20769 R000.0076;21426 R000.0029;21488 R000.0030;20708 R000.0031;20775 R000.0032;21427 R000.0033;21489 R000.0034;21431 R000.0035;21489 R000.0077;21534 R000.0037;21549 R000.0038"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.DegreeTransfer.More.x4_510_0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨510, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04462 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (1612135) 67108864, degreeTerms% "04462 1;04465 -1;16112 -1;16133 -1;17581 -1;17628 -2;17572 -1;20700 -1;20768 -1;17583 -2;17633 -2;20706 -2;20769 -4;20701 -2;21426 -2;21488 -2;20708 -1;20775 -1;21431 -1;21489 -2;21427 -1;21534 -1;21549 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04465 R000.0073;16112 R000.0007;16133 R000.0008;17572 R000.0009;17628 R000.0010;17581 R000.0011;17628 R000.0074;20700 R000.0013;20768 R000.0014;17583 R000.0015;17633 R000.0016;20701 R000.0017;20769 R000.0018;20706 R000.0019;20769 R000.0075;21426 R000.0021;21488 R000.0022;17583 R000.0023;17633 R000.0024;20701 R000.0025;20769 R000.0026;20706 R000.0027;20769 R000.0076;21426 R000.0029;21488 R000.0030;20708 R000.0031;20775 R000.0032;21427 R000.0033;21489 R000.0034;21431 R000.0035;21489 R000.0077;21534 R000.0037;21549 R000.0038"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.DegreeTransfer.More.x4_510_0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨510, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04462 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-67004648451298288956245770877) 2535301200456458802993406410752, degreeTerms% "04462 1;04464 -1;17519 -1;17572 -1;17581 -1;17628 -1;20660 -1;20700 -2;20768 -1;20661 -2;20701 -2;20706 -2;20769 -2;21390 -2;21426 -4;21488 -2;21391 -1;21427 -1;21431 -1;21489 -1;21525 -1;21534 -2;21549 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04464 R000.0073;17519 R000.0055;17572 R000.0009;17581 R000.0040;17628 R000.0010;20660 R000.0056;20700 R000.0013;20700 R000.0078;20768 R000.0014;20661 R000.0057;20701 R000.0017;20706 R000.0044;20769 R000.0018;21390 R000.0058;21426 R000.0021;21426 R000.0079;21488 R000.0022;20661 R000.0059;20701 R000.0025;20706 R000.0048;20769 R000.0026;21390 R000.0060;21426 R000.0029;21426 R000.0080;21488 R000.0030;21391 R000.0061;21427 R000.0033;21431 R000.0052;21489 R000.0034;21525 R000.0062;21534 R000.0037;21534 R000.0081;21549 R000.0038"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.DegreeTransfer.More.x4_510_2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨510, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04462 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-443399) 16777216, degreeTerms% "04462 1;04464 -1;17519 -1;17581 -1;17572 -1;17628 -1;20660 -1;20700 -2;20768 -1;20661 -2;20706 -2;20701 -2;20769 -2;21390 -2;21426 -4;21488 -2;21391 -1;21431 -1;21427 -1;21489 -1;21525 -1;21534 -2;21549 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04464 R000.0073;17519 R000.0055;17572 R000.0009;17581 R000.0040;17628 R000.0010;20660 R000.0056;20700 R000.0013;20700 R000.0078;20768 R000.0014;20661 R000.0057;20701 R000.0017;20706 R000.0044;20769 R000.0018;21390 R000.0058;21426 R000.0021;21426 R000.0079;21488 R000.0022;20661 R000.0059;20701 R000.0025;20706 R000.0048;20769 R000.0026;21390 R000.0060;21426 R000.0029;21426 R000.0080;21488 R000.0030;21391 R000.0061;21427 R000.0033;21431 R000.0052;21489 R000.0034;21525 R000.0062;21534 R000.0037;21534 R000.0081;21549 R000.0038"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.DegreeTransfer.More.x4_510_2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨510, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04462 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2395699614475736255063126237909) 20282409603651670423947251286016, degreeTerms% "04462 1;04463 -1;17524 -1;17583 -2;17633 -1;20661 -2;20701 -2;20706 -2;20769 -2;21390 -1;21426 -2;21488 -1;20667 -1;20708 -2;20775 -1;21391 -2;21427 -2;21431 -2;21489 -2;21525 -1;21534 -2;21549 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04463 R000.0069;17524 R000.0070;17583 R000.0015;17583 R000.0082;17633 R000.0016;20661 R000.0057;20701 R000.0017;20706 R000.0044;20769 R000.0018;20661 R000.0083;20706 R000.0019;20701 R000.0045;20769 R000.0075;21390 R000.0058;21426 R000.0021;21426 R000.0079;21488 R000.0022;20667 R000.0071;20708 R000.0031;20708 R000.0084;20775 R000.0032;21391 R000.0061;21427 R000.0033;21431 R000.0052;21489 R000.0034;21391 R000.0085;21431 R000.0035;21427 R000.0053;21489 R000.0077;21525 R000.0062;21534 R000.0037;21534 R000.0081;21549 R000.0038"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.DegreeTransfer.More.x4_510_4 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 4 row15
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

end EN.Certificate.ReplayDegreeRows.Rows03264
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03280

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨510, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04462 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-7926707) 67108864, degreeTerms% "04462 1;04463 -1;17524 -1;17583 -2;17633 -1;20661 -2;20701 -2;20706 -2;20769 -2;21390 -1;21426 -2;21488 -1;20667 -1;20708 -2;20775 -1;21391 -2;21427 -2;21431 -2;21489 -2;21525 -1;21534 -2;21549 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04463 R000.0069;17524 R000.0070;17583 R000.0015;17583 R000.0082;17633 R000.0016;20661 R000.0057;20701 R000.0017;20706 R000.0044;20769 R000.0018;20661 R000.0083;20706 R000.0019;20701 R000.0045;20769 R000.0075;21390 R000.0058;21426 R000.0021;21426 R000.0079;21488 R000.0022;20667 R000.0071;20708 R000.0031;20708 R000.0084;20775 R000.0032;21391 R000.0061;21427 R000.0033;21431 R000.0052;21489 R000.0034;21391 R000.0085;21431 R000.0035;21427 R000.0053;21489 R000.0077;21525 R000.0062;21534 R000.0037;21534 R000.0081;21549 R000.0038"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.DegreeTransfer.More.x4_510_4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04466 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-184041) 67108864, degreeTerms% "04466 1;04468 -1;16117 -1;16134 -1;17592 -4;17636 -4;20720 -6;20779 -6;21443 -4;21497 -4;21537 -1;21550 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04468 R000.0086;16117 R000.0087;16134 R000.0088;17592 R000.0089;17636 R000.0090;17592 R000.0091;17636 R000.0092;20720 R000.0093;20779 R000.0094;17592 R000.0095;17636 R000.0096;20720 R000.0097;20779 R000.0098;20720 R000.0099;20779 R000.0100;21443 R000.0101;21497 R000.0102;17592 R000.0103;17636 R000.0104;20720 R000.0105;20779 R000.0106;20720 R000.0107;20779 R000.0108;21443 R000.0109;21497 R000.0110;20720 R000.0111;20779 R000.0112;21443 R000.0113;21497 R000.0114;21443 R000.0115;21497 R000.0116;21537 R000.0117;21550 R000.0118"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.DegreeTransfer.More.x4_511_0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-184041) 67108864, degreeTerms% "04466 1;04468 -1;16117 -1;16134 -1;17592 -4;17636 -4;20720 -6;20779 -6;21443 -4;21497 -4;21537 -1;21550 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04466 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (30051) 67108864, degreeTerms% "04466 1;04467 -1;17527 -1;17592 -2;17636 -1;20671 -3;20720 -6;20779 -3;21399 -3;21443 -6;21497 -3;21526 -1;21537 -2;21550 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04467 R000.0119;17527 R000.0120;17592 R000.0089;17592 R000.0121;17636 R000.0090;20671 R000.0122;20720 R000.0093;20720 R000.0123;20779 R000.0094;20671 R000.0124;20720 R000.0097;20720 R000.0125;20779 R000.0098;21399 R000.0126;21443 R000.0101;21443 R000.0127;21497 R000.0102;20671 R000.0128;20720 R000.0105;20720 R000.0129;20779 R000.0106;21399 R000.0130;21443 R000.0109;21443 R000.0131;21497 R000.0110;21399 R000.0132;21443 R000.0113;21443 R000.0133;21497 R000.0114;21526 R000.0134;21537 R000.0117;21537 R000.0135;21550 R000.0118"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.DegreeTransfer.More.x4_511_2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (30051) 67108864, degreeTerms% "04466 1;04467 -1;17527 -1;17592 -2;17636 -1;20671 -3;20720 -6;20779 -3;21399 -3;21443 -6;21497 -3;21526 -1;21537 -2;21550 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def row5 : WeightedRow := ⟨mkRat (30051) 67108864, degreeTerms% "04466 1;04467 -1;17527 -1;17592 -2;17636 -1;20671 -3;20720 -6;20779 -3;21399 -3;21443 -6;21497 -3;21526 -1;21537 -2;21550 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def row6 : WeightedRow := ⟨mkRat (30051) 67108864, degreeTerms% "04466 1;04467 -1;17527 -1;17592 -2;17636 -1;20671 -3;20720 -6;20779 -3;21399 -3;21443 -6;21497 -3;21526 -1;21537 -2;21550 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04469 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (639501) 67108864, degreeTerms% "04469 1;04473 -1;16118 -1;16135 -1;17593 -1;17637 -1;17595 -3;17638 -3;20722 -3;20781 -3;20723 -3;20782 -3;21445 -3;21499 -3;21446 -1;21500 -1;21539 -1;21552 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04473 P002.0881;16118 R000.0087;16135 R000.0088;17593 R000.0089;17637 R000.0090;17595 R000.0091;17638 R000.0092;20722 R000.0093;20781 R000.0094;17595 R000.0095;17638 R000.0096;20722 R000.0097;20781 R000.0098;20723 R000.0099;20782 R000.0100;21445 R000.0101;21499 R000.0102;17595 R000.0103;17638 R000.0104;20722 R000.0105;20781 R000.0106;20723 R000.0107;20782 R000.0108;21445 R000.0109;21499 R000.0110;20723 R000.0111;20782 R000.0112;21445 R000.0113;21499 R000.0114;21446 R000.0115;21500 R000.0116;21539 R000.0117;21552 R000.0118"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.DegreeTransfer.More.x4_511_0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04469 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-23845) 8388608, degreeTerms% "04469 1;04472 -1;16120 -1;16135 -1;17596 -1;17637 -1;17597 -3;17638 -3;20724 -3;20781 -3;20725 -3;20782 -3;21447 -3;21499 -3;21448 -1;21500 -1;21540 -1;21552 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04472 P002.0881;16120 R000.0136;16135 R000.0088;17596 R000.0121;17637 R000.0090;17597 R000.0137;17638 R000.0092;20724 R000.0123;20781 R000.0094;17597 R000.0138;17638 R000.0096;20724 R000.0125;20781 R000.0098;20725 R000.0139;20782 R000.0100;21447 R000.0127;21499 R000.0102;17597 R000.0140;17638 R000.0104;20724 R000.0129;20781 R000.0106;20725 R000.0141;20782 R000.0108;21447 R000.0131;21499 R000.0110;20725 R000.0142;20782 R000.0112;21447 R000.0133;21499 R000.0114;21448 R000.0143;21500 R000.0116;21540 R000.0135;21552 R000.0118"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.DegreeTransfer.More.x4_511_1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04469 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (125541) 33554432, degreeTerms% "04469 1;04471 -1;17528 -1;17593 -1;17596 -1;17637 -1;20672 -3;20722 -3;20724 -3;20781 -3;21400 -3;21445 -3;21447 -3;21499 -3;21527 -1;21539 -1;21540 -1;21552 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04471 P002.0881;17528 R000.0120;17593 R000.0089;17596 R000.0121;17637 R000.0090;20672 R000.0122;20722 R000.0093;20724 R000.0123;20781 R000.0094;20672 R000.0124;20722 R000.0097;20724 R000.0125;20781 R000.0098;21400 R000.0126;21445 R000.0101;21447 R000.0127;21499 R000.0102;20672 R000.0128;20722 R000.0105;20724 R000.0129;20781 R000.0106;21400 R000.0130;21445 R000.0109;21447 R000.0131;21499 R000.0110;21400 R000.0132;21445 R000.0113;21447 R000.0133;21499 R000.0114;21527 R000.0134;21539 R000.0117;21540 R000.0135;21552 R000.0118"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.DegreeTransfer.More.x4_511_2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04469 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-13549) 67108864, degreeTerms% "04469 1;04470 -1;17529 -1;17595 -1;17597 -1;17638 -1;20672 -1;20722 -1;20724 -1;20781 -1;20673 -2;20723 -2;20725 -2;20782 -2;21400 -2;21445 -2;21447 -2;21499 -2;21401 -1;21446 -1;21448 -1;21500 -1;21527 -1;21539 -1;21540 -1;21552 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04470 R000.0144;17529 R000.0145;17595 R000.0091;17597 R000.0137;17638 R000.0092;20672 R000.0122;20722 R000.0093;20724 R000.0123;20781 R000.0094;20673 R000.0146;20723 R000.0099;20725 R000.0139;20782 R000.0100;21400 R000.0126;21445 R000.0101;21447 R000.0127;21499 R000.0102;20673 R000.0147;20723 R000.0107;20725 R000.0141;20782 R000.0108;21400 R000.0130;21445 R000.0109;21447 R000.0131;21499 R000.0110;21401 R000.0148;21446 R000.0115;21448 R000.0143;21500 R000.0116;21527 R000.0134;21539 R000.0117;21540 R000.0135;21552 R000.0118"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.DegreeTransfer.More.x4_511_3 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-13549) 67108864, degreeTerms% "04469 1;04470 -1;17529 -1;17595 -1;17597 -1;17638 -1;20672 -1;20722 -1;20724 -1;20781 -1;20673 -2;20723 -2;20725 -2;20782 -2;21400 -2;21445 -2;21447 -2;21499 -2;21401 -1;21446 -1;21448 -1;21500 -1;21527 -1;21539 -1;21540 -1;21552 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def row12 : WeightedRow := ⟨mkRat (-13549) 67108864, degreeTerms% "04469 1;04470 -1;17529 -1;17595 -1;17597 -1;17638 -1;20672 -1;20722 -1;20724 -1;20781 -1;20673 -2;20723 -2;20725 -2;20782 -2;21400 -2;21445 -2;21447 -2;21499 -2;21401 -1;21446 -1;21448 -1;21500 -1;21527 -1;21539 -1;21540 -1;21552 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04474 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (509169) 67108864, degreeTerms% "04474 1;04478 -1;16121 -1;16136 -1;17599 -1;17640 -1;17610 -3;17647 -3;20733 -3;20791 -3;20741 -3;20799 -3;21456 -3;21509 -3;21464 -1;21517 -1;21542 -1;21554 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04478 P002.0881;16121 R000.0087;16136 R000.0088;17599 R000.0089;17640 R000.0090;17610 R000.0091;17647 R000.0092;20733 R000.0093;20791 R000.0094;17610 R000.0095;17647 R000.0096;20733 R000.0097;20791 R000.0098;20741 R000.0099;20799 R000.0100;21456 R000.0101;21509 R000.0102;17610 R000.0103;17647 R000.0104;20733 R000.0105;20791 R000.0106;20741 R000.0107;20799 R000.0108;21456 R000.0109;21509 R000.0110;20741 R000.0111;20799 R000.0112;21456 R000.0113;21509 R000.0114;21464 R000.0115;21517 R000.0116;21542 R000.0117;21554 R000.0118"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.DegreeTransfer.More.x4_511_0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04474 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-720057) 67108864, degreeTerms% "04474 1;04477 -1;16128 -1;16136 -1;17616 -1;17640 -1;17619 -3;17647 -3;20747 -3;20791 -3;20752 -3;20799 -3;21468 -3;21509 -3;21473 -1;21517 -1;21546 -1;21554 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04477 P002.0881;16128 R000.0136;16136 R000.0088;17616 R000.0121;17640 R000.0090;17619 R000.0137;17647 R000.0092;20747 R000.0123;20791 R000.0094;17619 R000.0138;17647 R000.0096;20747 R000.0125;20791 R000.0098;20752 R000.0139;20799 R000.0100;21468 R000.0127;21509 R000.0102;17619 R000.0140;17647 R000.0104;20747 R000.0129;20791 R000.0106;20752 R000.0141;20799 R000.0108;21468 R000.0131;21509 R000.0110;20752 R000.0142;20799 R000.0112;21468 R000.0133;21509 R000.0114;21473 R000.0143;21517 R000.0116;21546 R000.0135;21554 R000.0118"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.DegreeTransfer.More.x4_511_1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04474 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (1081435) 67108864, degreeTerms% "04474 1;04476 -1;17531 -1;17599 -1;17616 -1;17640 -1;20675 -3;20733 -3;20747 -3;20791 -3;21403 -3;21456 -3;21468 -3;21509 -3;21529 -1;21542 -1;21546 -1;21554 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04476 P002.0881;17531 R000.0120;17599 R000.0089;17616 R000.0121;17640 R000.0090;20675 R000.0122;20733 R000.0093;20747 R000.0123;20791 R000.0094;20675 R000.0124;20733 R000.0097;20747 R000.0125;20791 R000.0098;21403 R000.0126;21456 R000.0101;21468 R000.0127;21509 R000.0102;20675 R000.0128;20733 R000.0105;20747 R000.0129;20791 R000.0106;21403 R000.0130;21456 R000.0109;21468 R000.0131;21509 R000.0110;21403 R000.0132;21456 R000.0113;21468 R000.0133;21509 R000.0114;21529 R000.0134;21542 R000.0117;21546 R000.0135;21554 R000.0118"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.DegreeTransfer.More.x4_511_2 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows03280
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03296

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04474 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-70963) 16777216, degreeTerms% "04474 1;04475 -1;17536 -1;17610 -1;17619 -1;17647 -1;20675 -1;20733 -1;20747 -1;20791 -1;20683 -2;20741 -2;20752 -2;20799 -2;21403 -2;21456 -2;21468 -2;21509 -2;21411 -1;21464 -1;21473 -1;21517 -1;21529 -1;21542 -1;21546 -1;21554 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04475 R000.0144;17536 R000.0145;17610 R000.0091;17619 R000.0137;17647 R000.0092;20675 R000.0122;20733 R000.0093;20747 R000.0123;20791 R000.0094;20683 R000.0146;20741 R000.0099;20752 R000.0139;20799 R000.0100;21403 R000.0126;21456 R000.0101;21468 R000.0127;21509 R000.0102;20683 R000.0147;20741 R000.0107;20752 R000.0141;20799 R000.0108;21403 R000.0130;21456 R000.0109;21468 R000.0131;21509 R000.0110;21411 R000.0148;21464 R000.0115;21473 R000.0143;21517 R000.0116;21529 R000.0134;21542 R000.0117;21546 R000.0135;21554 R000.0118"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.DegreeTransfer.More.x4_511_3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-70963) 16777216, degreeTerms% "04474 1;04475 -1;17536 -1;17610 -1;17619 -1;17647 -1;20675 -1;20733 -1;20747 -1;20791 -1;20683 -2;20741 -2;20752 -2;20799 -2;21403 -2;21456 -2;21468 -2;21509 -2;21411 -1;21464 -1;21473 -1;21517 -1;21529 -1;21542 -1;21546 -1;21554 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def row2 : WeightedRow := ⟨mkRat (-70963) 16777216, degreeTerms% "04474 1;04475 -1;17536 -1;17610 -1;17619 -1;17647 -1;20675 -1;20733 -1;20747 -1;20791 -1;20683 -2;20741 -2;20752 -2;20799 -2;21403 -2;21456 -2;21468 -2;21509 -2;21411 -1;21464 -1;21473 -1;21517 -1;21529 -1;21542 -1;21546 -1;21554 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04479 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-207563) 16777216, degreeTerms% "04479 1;04483 -1;16122 -1;16137 -1;17601 -2;17642 -2;20734 -1;20792 -1;17611 -2;17648 -2;20735 -4;20793 -4;21457 -2;21510 -2;20742 -1;20800 -1;21458 -2;21511 -2;21543 -1;21555 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04483 P002.0881;16122 R000.0087;16137 R000.0088;17601 R000.0089;17642 R000.0090;17601 R000.0091;17642 R000.0092;20734 R000.0093;20792 R000.0094;17611 R000.0095;17648 R000.0096;20735 R000.0097;20793 R000.0098;20735 R000.0099;20793 R000.0100;21457 R000.0101;21510 R000.0102;17611 R000.0103;17648 R000.0104;20735 R000.0105;20793 R000.0106;20735 R000.0107;20793 R000.0108;21457 R000.0109;21510 R000.0110;20742 R000.0111;20800 R000.0112;21458 R000.0113;21511 R000.0114;21458 R000.0115;21511 R000.0116;21543 R000.0117;21555 R000.0118"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.DegreeTransfer.More.x4_511_0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04479 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-684521) 33554432, degreeTerms% "04479 1;04482 -1;16129 -1;16137 -1;17617 -2;17642 -2;20748 -1;20792 -1;17620 -2;17648 -2;20749 -4;20793 -4;21469 -2;21510 -2;20753 -1;20800 -1;21470 -2;21511 -2;21547 -1;21555 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04482 P002.0881;16129 R000.0136;16137 R000.0088;17617 R000.0121;17642 R000.0090;17617 R000.0137;17642 R000.0092;20748 R000.0123;20792 R000.0094;17620 R000.0138;17648 R000.0096;20749 R000.0125;20793 R000.0098;20749 R000.0139;20793 R000.0100;21469 R000.0127;21510 R000.0102;17620 R000.0140;17648 R000.0104;20749 R000.0129;20793 R000.0106;20749 R000.0141;20793 R000.0108;21469 R000.0131;21510 R000.0110;20753 R000.0142;20800 R000.0112;21470 R000.0133;21511 R000.0114;21470 R000.0143;21511 R000.0116;21547 R000.0135;21555 R000.0118"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.DegreeTransfer.More.x4_511_1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04479 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (704981) 67108864, degreeTerms% "04479 1;04481 -1;17532 -1;17601 -1;17617 -1;17642 -1;20676 -1;20734 -1;20748 -1;20792 -1;20677 -2;20735 -2;20749 -2;20793 -2;21404 -2;21457 -2;21469 -2;21510 -2;21405 -1;21458 -1;21470 -1;21511 -1;21530 -1;21543 -1;21547 -1;21555 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04481 R000.0149;17532 R000.0120;17601 R000.0089;17617 R000.0121;17642 R000.0090;20676 R000.0122;20734 R000.0093;20748 R000.0123;20792 R000.0094;20677 R000.0124;20735 R000.0097;20749 R000.0125;20793 R000.0098;21404 R000.0126;21457 R000.0101;21469 R000.0127;21510 R000.0102;20677 R000.0128;20735 R000.0105;20749 R000.0129;20793 R000.0106;21404 R000.0130;21457 R000.0109;21469 R000.0131;21510 R000.0110;21405 R000.0132;21458 R000.0113;21470 R000.0133;21511 R000.0114;21530 R000.0134;21543 R000.0117;21547 R000.0135;21555 R000.0118"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.DegreeTransfer.More.x4_511_2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (704981) 67108864, degreeTerms% "04479 1;04481 -1;17532 -1;17601 -1;17617 -1;17642 -1;20676 -1;20734 -1;20748 -1;20792 -1;20677 -2;20735 -2;20749 -2;20793 -2;21404 -2;21457 -2;21469 -2;21510 -2;21405 -1;21458 -1;21470 -1;21511 -1;21530 -1;21543 -1;21547 -1;21555 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04479 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (118433) 67108864, degreeTerms% "04479 1;04480 -1;17537 -1;17611 -1;17620 -1;17648 -1;20677 -2;20735 -2;20749 -2;20793 -2;21404 -1;21457 -1;21469 -1;21510 -1;20684 -1;20742 -1;20753 -1;20800 -1;21405 -2;21458 -2;21470 -2;21511 -2;21530 -1;21543 -1;21547 -1;21555 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04480 R000.0150;17537 R000.0151;17611 R000.0095;17620 R000.0138;17648 R000.0096;20677 R000.0124;20735 R000.0097;20749 R000.0125;20793 R000.0098;20677 R000.0146;20735 R000.0099;20749 R000.0139;20793 R000.0100;21404 R000.0126;21457 R000.0101;21469 R000.0127;21510 R000.0102;20684 R000.0152;20742 R000.0111;20753 R000.0142;20800 R000.0112;21405 R000.0132;21458 R000.0113;21470 R000.0133;21511 R000.0114;21405 R000.0148;21458 R000.0115;21470 R000.0143;21511 R000.0116;21530 R000.0134;21543 R000.0117;21547 R000.0135;21555 R000.0118"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.DegreeTransfer.More.x4_511_4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (118433) 67108864, degreeTerms% "04479 1;04480 -1;17537 -1;17611 -1;17620 -1;17648 -1;20677 -2;20735 -2;20749 -2;20793 -2;21404 -1;21457 -1;21469 -1;21510 -1;20684 -1;20742 -1;20753 -1;20800 -1;21405 -2;21458 -2;21470 -2;21511 -2;21530 -1;21543 -1;21547 -1;21555 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04484 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-262371) 67108864, degreeTerms% "04484 1;04487 -1;16124 -1;16138 -1;17602 -1;17643 -1;17613 -3;17649 -3;20736 -3;20794 -3;20744 -3;20801 -3;21459 -3;21512 -3;21466 -1;21518 -1;21544 -1;21556 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04487 R000.0086;16124 R000.0087;16138 R000.0088;17602 R000.0089;17643 R000.0090;17613 R000.0091;17649 R000.0092;20736 R000.0093;20794 R000.0094;17613 R000.0095;17649 R000.0096;20736 R000.0097;20794 R000.0098;20744 R000.0099;20801 R000.0100;21459 R000.0101;21512 R000.0102;17613 R000.0103;17649 R000.0104;20736 R000.0105;20794 R000.0106;20744 R000.0107;20801 R000.0108;21459 R000.0109;21512 R000.0110;20744 R000.0111;20801 R000.0112;21459 R000.0113;21512 R000.0114;21466 R000.0115;21518 R000.0116;21544 R000.0117;21556 R000.0118"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.DegreeTransfer.More.x4_511_0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-262371) 67108864, degreeTerms% "04484 1;04487 -1;16124 -1;16138 -1;17602 -1;17643 -1;17613 -3;17649 -3;20736 -3;20794 -3;20744 -3;20801 -3;21459 -3;21512 -3;21466 -1;21518 -1;21544 -1;21556 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04484 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-234551) 67108864, degreeTerms% "04484 1;04486 -1;17533 -1;17602 -2;17643 -1;20678 -3;20736 -6;20794 -3;21406 -3;21459 -6;21512 -3;21531 -1;21544 -2;21556 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04486 P002.0881;17533 R000.0120;17602 R000.0089;17602 R000.0121;17643 R000.0090;20678 R000.0122;20736 R000.0093;20736 R000.0123;20794 R000.0094;20678 R000.0124;20736 R000.0097;20736 R000.0125;20794 R000.0098;21406 R000.0126;21459 R000.0101;21459 R000.0127;21512 R000.0102;20678 R000.0128;20736 R000.0105;20736 R000.0129;20794 R000.0106;21406 R000.0130;21459 R000.0109;21459 R000.0131;21512 R000.0110;21406 R000.0132;21459 R000.0113;21459 R000.0133;21512 R000.0114;21531 R000.0134;21544 R000.0117;21544 R000.0135;21556 R000.0118"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.DegreeTransfer.More.x4_511_2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04484 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-166131) 16777216, degreeTerms% "04484 1;04485 -1;17538 -1;17613 -2;17649 -1;20678 -1;20736 -2;20794 -1;20685 -2;20744 -4;20801 -2;21406 -2;21459 -4;21512 -2;21412 -1;21466 -2;21518 -1;21531 -1;21544 -2;21556 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04485 R000.0144;17538 R000.0145;17613 R000.0091;17613 R000.0137;17649 R000.0092;20678 R000.0122;20736 R000.0093;20736 R000.0123;20794 R000.0094;20685 R000.0146;20744 R000.0099;20744 R000.0139;20801 R000.0100;21406 R000.0126;21459 R000.0101;21459 R000.0127;21512 R000.0102;20685 R000.0147;20744 R000.0107;20744 R000.0141;20801 R000.0108;21406 R000.0130;21459 R000.0109;21459 R000.0131;21512 R000.0110;21412 R000.0148;21466 R000.0115;21466 R000.0143;21518 R000.0116;21531 R000.0134;21544 R000.0117;21544 R000.0135;21556 R000.0118"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.DegreeTransfer.More.x4_511_3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-166131) 16777216, degreeTerms% "04484 1;04485 -1;17538 -1;17613 -2;17649 -1;20678 -1;20736 -2;20794 -1;20685 -2;20744 -4;20801 -2;21406 -2;21459 -4;21512 -2;21412 -1;21466 -2;21518 -1;21531 -1;21544 -2;21556 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def row14 : WeightedRow := ⟨mkRat (-166131) 16777216, degreeTerms% "04484 1;04485 -1;17538 -1;17613 -2;17649 -1;20678 -1;20736 -2;20794 -1;20685 -2;20744 -4;20801 -2;21406 -2;21459 -4;21512 -2;21412 -1;21466 -2;21518 -1;21531 -1;21544 -2;21556 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04488 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (124915) 8388608, degreeTerms% "04488 1;04491 -1;16125 -1;16139 -1;17603 -1;17645 -2;17612 -1;20737 -1;20795 -1;17614 -2;17650 -2;20738 -2;20796 -4;20743 -2;21460 -2;21513 -2;20745 -1;20802 -1;21461 -1;21514 -2;21465 -1;21545 -1;21557 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04491 R000.0153;16125 R000.0087;16139 R000.0088;17603 R000.0089;17645 R000.0090;17612 R000.0091;17645 R000.0154;20737 R000.0093;20795 R000.0094;17614 R000.0095;17650 R000.0096;20738 R000.0097;20796 R000.0098;20743 R000.0099;20796 R000.0155;21460 R000.0101;21513 R000.0102;17614 R000.0103;17650 R000.0104;20738 R000.0105;20796 R000.0106;20743 R000.0107;20796 R000.0156;21460 R000.0109;21513 R000.0110;20745 R000.0111;20802 R000.0112;21461 R000.0113;21514 R000.0114;21465 R000.0115;21514 R000.0157;21545 R000.0117;21557 R000.0118"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.DegreeTransfer.More.x4_511_0 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows03296
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03312

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04488 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (124915) 8388608, degreeTerms% "04488 1;04491 -1;16125 -1;16139 -1;17612 -1;17645 -2;17603 -1;20737 -1;20795 -1;17614 -2;17650 -2;20743 -2;20796 -4;20738 -2;21460 -2;21513 -2;20745 -1;20802 -1;21465 -1;21514 -2;21461 -1;21545 -1;21557 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04491 R000.0153;16125 R000.0087;16139 R000.0088;17603 R000.0089;17645 R000.0090;17612 R000.0091;17645 R000.0154;20737 R000.0093;20795 R000.0094;17614 R000.0095;17650 R000.0096;20738 R000.0097;20796 R000.0098;20743 R000.0099;20796 R000.0155;21460 R000.0101;21513 R000.0102;17614 R000.0103;17650 R000.0104;20738 R000.0105;20796 R000.0106;20743 R000.0107;20796 R000.0156;21460 R000.0109;21513 R000.0110;20745 R000.0111;20802 R000.0112;21461 R000.0113;21514 R000.0114;21465 R000.0115;21514 R000.0157;21545 R000.0117;21557 R000.0118"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.DegreeTransfer.More.x4_511_0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04488 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-28855) 4194304, degreeTerms% "04488 1;04490 -1;17534 -1;17603 -1;17612 -1;17645 -1;20679 -1;20737 -2;20795 -1;20680 -2;20738 -2;20743 -2;20796 -2;21407 -2;21460 -4;21513 -2;21408 -1;21461 -1;21465 -1;21514 -1;21532 -1;21545 -2;21557 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04490 R000.0153;17534 R000.0120;17603 R000.0089;17612 R000.0121;17645 R000.0090;20679 R000.0122;20737 R000.0093;20737 R000.0158;20795 R000.0094;20680 R000.0124;20738 R000.0097;20743 R000.0125;20796 R000.0098;21407 R000.0126;21460 R000.0101;21460 R000.0159;21513 R000.0102;20680 R000.0128;20738 R000.0105;20743 R000.0129;20796 R000.0106;21407 R000.0130;21460 R000.0109;21460 R000.0160;21513 R000.0110;21408 R000.0132;21461 R000.0113;21465 R000.0133;21514 R000.0114;21532 R000.0134;21545 R000.0117;21545 R000.0161;21557 R000.0118"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.DegreeTransfer.More.x4_511_2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04488 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-28855) 4194304, degreeTerms% "04488 1;04490 -1;17534 -1;17612 -1;17603 -1;17645 -1;20679 -1;20737 -2;20795 -1;20680 -2;20743 -2;20738 -2;20796 -2;21407 -2;21460 -4;21513 -2;21408 -1;21465 -1;21461 -1;21514 -1;21532 -1;21545 -2;21557 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04490 R000.0153;17534 R000.0120;17603 R000.0089;17612 R000.0121;17645 R000.0090;20679 R000.0122;20737 R000.0093;20737 R000.0158;20795 R000.0094;20680 R000.0124;20738 R000.0097;20743 R000.0125;20796 R000.0098;21407 R000.0126;21460 R000.0101;21460 R000.0159;21513 R000.0102;20680 R000.0128;20738 R000.0105;20743 R000.0129;20796 R000.0106;21407 R000.0130;21460 R000.0109;21460 R000.0160;21513 R000.0110;21408 R000.0132;21461 R000.0113;21465 R000.0133;21514 R000.0114;21532 R000.0134;21545 R000.0117;21545 R000.0161;21557 R000.0118"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.DegreeTransfer.More.x4_511_2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04488 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-111139) 2097152, degreeTerms% "04488 1;04489 -1;17539 -1;17614 -2;17650 -1;20680 -2;20738 -2;20743 -2;20796 -2;21407 -1;21460 -2;21513 -1;20686 -1;20745 -2;20802 -1;21408 -2;21461 -2;21465 -2;21514 -2;21532 -1;21545 -2;21557 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04489 R000.0150;17539 R000.0151;17614 R000.0095;17614 R000.0162;17650 R000.0096;20680 R000.0124;20738 R000.0097;20743 R000.0125;20796 R000.0098;20680 R000.0163;20743 R000.0099;20738 R000.0139;20796 R000.0155;21407 R000.0126;21460 R000.0101;21460 R000.0159;21513 R000.0102;20686 R000.0152;20745 R000.0111;20745 R000.0164;20802 R000.0112;21408 R000.0132;21461 R000.0113;21465 R000.0133;21514 R000.0114;21408 R000.0165;21465 R000.0115;21461 R000.0143;21514 R000.0157;21532 R000.0134;21545 R000.0117;21545 R000.0161;21557 R000.0118"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.DegreeTransfer.More.x4_511_4 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-111139) 2097152, degreeTerms% "04488 1;04489 -1;17539 -1;17614 -2;17650 -1;20680 -2;20738 -2;20743 -2;20796 -2;21407 -1;21460 -2;21513 -1;20686 -1;20745 -2;20802 -1;21408 -2;21461 -2;21465 -2;21514 -2;21532 -1;21545 -2;21557 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00400 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2501361) 33554432, degreeTerms% "00400 1;00401 -1;01847 -1;02430 -1;02625 -2;02929 -2;03220 -1;03466 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00401 P001.0481;01847 P001.0537;02430 P001.0577;02625 P001.0573;02929 P001.0528;02625 P001.0536;02929 P001.0570;03220 P001.0534;03466 P001.0530"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00400 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-362779) 67108864, degreeTerms% "00400 1;00413 -1;00946 -1;02430 -1;01622 -2;02929 -2;02363 -1;03466 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00413 P001.0481;00946 P001.0523;01622 P001.0524;01622 P001.0525;02363 P001.0526;02430 P001.0577;02929 P001.0528;02929 P001.0570;03466 P001.0530"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00400 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (1290585) 67108864, degreeTerms% "00400 1;00404 -1;01240 -1;02625 -1;01622 -1;02929 -1;02151 -1;03220 -1;02363 -1;03466 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00404 P001.0571;01240 P001.0572;01622 P001.0524;02151 P001.0532;02363 P001.0526;02625 P001.0573;02929 P001.0528;03220 P001.0534;03466 P001.0530"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (1290585) 67108864, degreeTerms% "00400 1;00404 -1;01240 -1;02625 -1;01622 -1;02929 -1;02151 -1;03220 -1;02363 -1;03466 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01843 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1639277) 67108864, degreeTerms% "01843 1;01847 -1;04496 -1;06074 -1;06213 -2;08662 -2;09093 -1;12024 -1;12321 -1;12376 -1;12547 -2;12674 -2;12964 -1;13323 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01847 P002.0921;04496 P002.0922;06074 P002.0923;06213 P002.0924;08662 P002.0925;06213 P002.0926;08662 P002.0927;09093 P002.0928;12024 P002.0929;12321 P002.0955;12376 P002.0931;12547 P002.0932;12674 P002.0933;12547 P002.0934;12674 P002.0935;12964 P002.0936;13323 P002.0937"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01843 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-911541) 33554432, degreeTerms% "01843 1;01846 -1;04755 -1;06074 -1;07132 -2;08662 -2;11947 -1;12024 -1;07248 -1;12376 -1;09906 -2;12674 -2;13106 -1;13323 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01846 P002.0921;04755 P002.0938;06074 P002.0923;07132 P002.0939;08662 P002.0925;07132 P002.0940;08662 P002.0927;11947 P002.0941;12024 P002.0929;07248 P002.0942;12376 P002.0931;09906 P002.0943;12674 P002.0933;09906 P002.0944;12674 P002.0935;13106 P002.0945;13323 P002.0937"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01843 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-166877) 8388608, degreeTerms% "01843 1;01845 -1;05176 -1;06213 -1;07132 -1;08662 -1;08543 -1;09093 -1;11947 -1;12024 -1;09536 -1;12547 -1;09906 -1;12674 -1;12797 -1;12964 -1;13106 -1;13323 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01845 P002.0946;05176 P002.0947;06213 P002.0924;07132 P002.0939;08662 P002.0925;08543 P002.0948;09093 P002.0928;11947 P002.0941;12024 P002.0929;09536 P002.0949;12547 P002.0932;09906 P002.0943;12674 P002.0933;12797 P002.0950;12964 P002.0936;13106 P002.0945;13323 P002.0937"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-166877) 8388608, degreeTerms% "01843 1;01845 -1;05176 -1;06213 -1;07132 -1;08662 -1;08543 -1;09093 -1;11947 -1;12024 -1;09536 -1;12547 -1;09906 -1;12674 -1;12797 -1;12964 -1;13106 -1;13323 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01843 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-2488825) 67108864, degreeTerms% "01843 1;01844 -1;06053 -1;12321 -1;07248 -1;12376 -1;09536 -2;12547 -2;09906 -2;12674 -2;12797 -1;12964 -1;13106 -1;13323 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01844 P002.0921;06053 P002.0951;12321 P002.0955;07248 P002.0942;12376 P002.0931;09536 P002.0949;12547 P002.0932;09906 P002.0943;12674 P002.0933;09536 P002.0952;12547 P002.0934;09906 P002.0944;12674 P002.0935;12797 P002.0950;12964 P002.0936;13106 P002.0945;13323 P002.0937"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04492 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-71849) 33554432, degreeTerms% "04492 1;04496 -1;16140 -1;16527 -1;16550 -2;17786 -2;17851 -1;21572 -1;21692 -2;22116 -2;22190 -4;22764 -4;22924 -2;23289 -2;23507 -1;23632 -1;23671 -2;23760 -2;23825 -1;23901 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04496 P002.0922;16140 R000.0166;16527 R000.0167;16550 R000.0168;17786 R000.0169;16550 R000.0170;17786 R000.0171;17851 R000.0172;21572 R000.0173;21692 R000.0174;22116 R000.0175;22190 R000.0176;22764 R000.0177;22190 R000.0178;22764 R000.0179;22924 R000.0180;23289 R000.0181;21692 R000.0182;22116 R000.0183;22190 R000.0184;22764 R000.0185;22190 R000.0186;22764 R000.0187;22924 R000.0188;23289 R000.0189;23507 R000.0190;23632 R000.0191;23671 R000.0192;23760 R000.0193;23671 R000.0194;23760 R000.0195;23825 R000.0196;23901 R000.0197"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.DegreeTransfer.More.x4_633_0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04492 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-38045) 524288, degreeTerms% "04492 1;04495 -1;16398 -1;16527 -1;17732 -2;17786 -2;21558 -1;21572 -1;22079 -2;22116 -2;22709 -4;22764 -4;23241 -2;23289 -2;23611 -1;23632 -1;23712 -2;23760 -2;23859 -1;23901 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04495 P002.0922;16398 R000.0198;16527 R000.0167;17732 R000.0199;17786 R000.0169;17732 R000.0200;17786 R000.0171;21558 R000.0201;21572 R000.0173;22079 R000.0202;22116 R000.0175;22709 R000.0203;22764 R000.0177;22709 R000.0204;22764 R000.0179;23241 R000.0205;23289 R000.0181;22079 R000.0206;22116 R000.0183;22709 R000.0207;22764 R000.0185;22709 R000.0208;22764 R000.0187;23241 R000.0209;23289 R000.0189;23611 R000.0210;23632 R000.0191;23712 R000.0211;23760 R000.0193;23712 R000.0212;23760 R000.0195;23859 R000.0213;23901 R000.0197"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.DegreeTransfer.More.x4_633_1 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows03312
end
end
end

/- ENReplay.Batches.Degree.B0052 -/
section
/- ENReplay.Batches.Degree.B0052 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows03328

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04492 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-100003) 67108864, degreeTerms% "04492 1;04494 -1;16415 -1;16550 -1;17732 -1;17786 -1;17767 -1;17851 -1;21558 -1;21572 -1;22145 -2;22190 -2;22709 -2;22764 -2;22885 -2;22924 -2;23241 -2;23289 -2;23648 -1;23671 -1;23712 -1;23760 -1;23791 -1;23825 -1;23859 -1;23901 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04494 R000.0214;16415 R000.0215;16550 R000.0168;17732 R000.0199;17786 R000.0169;17767 R000.0216;17851 R000.0172;21558 R000.0201;21572 R000.0173;22145 R000.0217;22190 R000.0176;22709 R000.0203;22764 R000.0177;22885 R000.0218;22924 R000.0180;23241 R000.0205;23289 R000.0181;22145 R000.0219;22190 R000.0184;22709 R000.0207;22764 R000.0185;22885 R000.0220;22924 R000.0188;23241 R000.0209;23289 R000.0189;23648 R000.0221;23671 R000.0192;23712 R000.0211;23760 R000.0193;23791 R000.0222;23825 R000.0196;23859 R000.0213;23901 R000.0197"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.DegreeTransfer.More.x4_633_2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-100003) 67108864, degreeTerms% "04492 1;04494 -1;16415 -1;16550 -1;17732 -1;17786 -1;17767 -1;17851 -1;21558 -1;21572 -1;22145 -2;22190 -2;22709 -2;22764 -2;22885 -2;22924 -2;23241 -2;23289 -2;23648 -1;23671 -1;23712 -1;23760 -1;23791 -1;23825 -1;23859 -1;23901 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04492 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-290631) 33554432, degreeTerms% "04492 1;04493 -1;21627 -1;21692 -1;22079 -1;22116 -1;22145 -2;22190 -2;22709 -2;22764 -2;22885 -1;22924 -1;23241 -1;23289 -1;23482 -1;23507 -1;23611 -1;23632 -1;23648 -2;23671 -2;23712 -2;23760 -2;23791 -1;23825 -1;23859 -1;23901 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04493 R000.0223;21627 R000.0224;21692 R000.0174;22079 R000.0202;22116 R000.0175;22145 R000.0217;22190 R000.0176;22709 R000.0203;22764 R000.0177;22145 R000.0225;22190 R000.0178;22709 R000.0204;22764 R000.0179;22885 R000.0218;22924 R000.0180;23241 R000.0205;23289 R000.0181;23482 R000.0226;23507 R000.0190;23611 R000.0210;23632 R000.0191;23648 R000.0221;23671 R000.0192;23712 R000.0211;23760 R000.0193;23648 R000.0227;23671 R000.0194;23712 R000.0212;23760 R000.0195;23791 R000.0222;23825 R000.0196;23859 R000.0213;23901 R000.0197"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.DegreeTransfer.More.x4_633_4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-290631) 33554432, degreeTerms% "04492 1;04493 -1;21627 -1;21692 -1;22079 -1;22116 -1;22145 -2;22190 -2;22709 -2;22764 -2;22885 -1;22924 -1;23241 -1;23289 -1;23482 -1;23507 -1;23611 -1;23632 -1;23648 -2;23671 -2;23712 -2;23760 -2;23791 -1;23825 -1;23859 -1;23901 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01859 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2503729) 67108864, degreeTerms% "01859 1;01863 -1;04502 -1;06086 -1;06227 -2;08676 -2;09104 -1;12035 -1;12297 -1;12399 -1;12555 -2;12706 -2;12970 -1;13329 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01863 P002.0921;04502 P002.0922;06086 P002.0923;06227 P002.0924;08676 P002.0925;06227 P002.0926;08676 P002.0927;09104 P002.0928;12035 P002.0929;12297 P002.0930;12399 P002.0931;12555 P002.0953;12706 P002.0933;12555 P002.0954;12706 P002.0935;12970 P002.0936;13329 P002.0937"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01859 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1464291) 33554432, degreeTerms% "01859 1;01862 -1;04774 -1;06086 -1;07152 -2;08676 -2;11952 -1;12035 -1;07259 -1;12399 -1;09941 -2;12706 -2;13116 -1;13329 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01862 P002.0921;04774 P002.0938;06086 P002.0923;07152 P002.0939;08676 P002.0925;07152 P002.0940;08676 P002.0927;11952 P002.0941;12035 P002.0929;07259 P002.0942;12399 P002.0931;09941 P002.0943;12706 P002.0933;09941 P002.0944;12706 P002.0935;13116 P002.0945;13329 P002.0937"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01859 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-148057) 4194304, degreeTerms% "01859 1;01861 -1;05183 -1;06227 -1;07152 -1;08676 -1;08549 -1;09104 -1;11952 -1;12035 -1;09569 -1;12555 -1;09941 -1;12706 -1;12807 -1;12970 -1;13116 -1;13329 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01861 P002.0946;05183 P002.0947;06227 P002.0924;07152 P002.0939;08676 P002.0925;08549 P002.0948;09104 P002.0928;11952 P002.0941;12035 P002.0929;09569 P002.0949;12555 P002.0953;09941 P002.0943;12706 P002.0933;12807 P002.0950;12970 P002.0936;13116 P002.0945;13329 P002.0937"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-148057) 4194304, degreeTerms% "01859 1;01861 -1;05183 -1;06227 -1;07152 -1;08676 -1;08549 -1;09104 -1;11952 -1;12035 -1;09569 -1;12555 -1;09941 -1;12706 -1;12807 -1;12970 -1;13116 -1;13329 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01859 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-5635649) 67108864, degreeTerms% "01859 1;01860 -1;05989 -1;12297 -1;07259 -1;12399 -1;09569 -2;12555 -2;09941 -2;12706 -2;12807 -1;12970 -1;13116 -1;13329 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01860 P002.0921;05989 P002.0951;12297 P002.0930;07259 P002.0942;12399 P002.0931;09569 P002.0949;12555 P002.0953;09941 P002.0943;12706 P002.0933;09569 P002.0952;12555 P002.0954;09941 P002.0944;12706 P002.0935;12807 P002.0950;12970 P002.0936;13116 P002.0945;13329 P002.0937"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04497 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-934863) 67108864, degreeTerms% "04497 1;04502 -1;16141 -1;16529 -1;16552 -2;17788 -2;17853 -1;21574 -1;21686 -1;22117 -1;22191 -2;22765 -2;22925 -1;23290 -1;21693 -1;22118 -1;22192 -2;22766 -2;22926 -1;23291 -1;23508 -1;23633 -1;23672 -2;23761 -2;23826 -1;23902 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04502 P002.0922;16141 R000.0166;16529 R000.0167;16552 R000.0168;17788 R000.0169;16552 R000.0170;17788 R000.0171;17853 R000.0172;21574 R000.0173;21686 R000.0174;22117 R000.0175;22191 R000.0176;22765 R000.0177;22191 R000.0178;22765 R000.0179;22925 R000.0180;23290 R000.0181;21693 R000.0182;22118 R000.0183;22192 R000.0184;22766 R000.0185;22192 R000.0186;22766 R000.0187;22926 R000.0188;23291 R000.0189;23508 R000.0190;23633 R000.0191;23672 R000.0192;23761 R000.0193;23672 R000.0194;23761 R000.0195;23826 R000.0196;23902 R000.0197"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.DegreeTransfer.More.x4_633_0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04497 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-736065) 33554432, degreeTerms% "04497 1;04501 -1;16399 -1;16529 -1;17733 -2;17788 -2;21559 -1;21574 -1;22080 -1;22117 -1;22710 -2;22765 -2;23242 -1;23290 -1;22081 -1;22118 -1;22711 -2;22766 -2;23243 -1;23291 -1;23612 -1;23633 -1;23713 -2;23761 -2;23860 -1;23902 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04501 P002.0922;16399 R000.0198;16529 R000.0167;17733 R000.0199;17788 R000.0169;17733 R000.0200;17788 R000.0171;21559 R000.0201;21574 R000.0173;22080 R000.0202;22117 R000.0175;22710 R000.0203;22765 R000.0177;22710 R000.0204;22765 R000.0179;23242 R000.0205;23290 R000.0181;22081 R000.0206;22118 R000.0183;22711 R000.0207;22766 R000.0185;22711 R000.0208;22766 R000.0187;23243 R000.0209;23291 R000.0189;23612 R000.0210;23633 R000.0191;23713 R000.0211;23761 R000.0193;23713 R000.0212;23761 R000.0195;23860 R000.0213;23902 R000.0197"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.DegreeTransfer.More.x4_633_1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04497 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-440785) 33554432, degreeTerms% "04497 1;04500 -1;16416 -1;16552 -1;17733 -1;17788 -1;17768 -1;17853 -1;21559 -1;21574 -1;22146 -1;22191 -1;22710 -1;22765 -1;22886 -1;22925 -1;23242 -1;23290 -1;22147 -1;22192 -1;22711 -1;22766 -1;22887 -1;22926 -1;23243 -1;23291 -1;23649 -1;23672 -1;23713 -1;23761 -1;23792 -1;23826 -1;23860 -1;23902 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04500 R000.0214;16416 R000.0215;16552 R000.0168;17733 R000.0199;17788 R000.0169;17768 R000.0216;17853 R000.0172;21559 R000.0201;21574 R000.0173;22146 R000.0217;22191 R000.0176;22710 R000.0203;22765 R000.0177;22886 R000.0218;22925 R000.0180;23242 R000.0205;23290 R000.0181;22147 R000.0219;22192 R000.0184;22711 R000.0207;22766 R000.0185;22887 R000.0220;22926 R000.0188;23243 R000.0209;23291 R000.0189;23649 R000.0221;23672 R000.0192;23713 R000.0211;23761 R000.0193;23792 R000.0222;23826 R000.0196;23860 R000.0213;23902 R000.0197"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.DegreeTransfer.More.x4_633_2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-440785) 33554432, degreeTerms% "04497 1;04500 -1;16416 -1;16552 -1;17733 -1;17788 -1;17768 -1;17853 -1;21559 -1;21574 -1;22146 -1;22191 -1;22710 -1;22765 -1;22886 -1;22925 -1;23242 -1;23290 -1;22147 -1;22192 -1;22711 -1;22766 -1;22887 -1;22926 -1;23243 -1;23291 -1;23649 -1;23672 -1;23713 -1;23761 -1;23792 -1;23826 -1;23860 -1;23902 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04497 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (1103991) 67108864, degreeTerms% "04497 1;04499 -1;21622 -1;21686 -1;22080 -1;22117 -1;22146 -2;22191 -2;22710 -2;22765 -2;22886 -1;22925 -1;23242 -1;23290 -1;23483 -1;23508 -1;23612 -1;23633 -1;23649 -2;23672 -2;23713 -2;23761 -2;23792 -1;23826 -1;23860 -1;23902 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04499 P002.0922;21622 R000.0224;21686 R000.0174;22080 R000.0202;22117 R000.0175;22146 R000.0217;22191 R000.0176;22710 R000.0203;22765 R000.0177;22146 R000.0225;22191 R000.0178;22710 R000.0204;22765 R000.0179;22886 R000.0218;22925 R000.0180;23242 R000.0205;23290 R000.0181;23483 R000.0226;23508 R000.0190;23612 R000.0210;23633 R000.0191;23649 R000.0221;23672 R000.0192;23713 R000.0211;23761 R000.0193;23649 R000.0227;23672 R000.0194;23713 R000.0212;23761 R000.0195;23792 R000.0222;23826 R000.0196;23860 R000.0213;23902 R000.0197"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.DegreeTransfer.More.x4_633_4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04497 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-145113) 33554432, degreeTerms% "04497 1;04498 -1;21628 -1;21693 -1;22081 -1;22118 -1;22147 -2;22192 -2;22711 -2;22766 -2;22887 -1;22926 -1;23243 -1;23291 -1;23483 -1;23508 -1;23612 -1;23633 -1;23649 -2;23672 -2;23713 -2;23761 -2;23792 -1;23826 -1;23860 -1;23902 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04498 P002.0922;21628 R000.0228;21693 R000.0182;22081 R000.0206;22118 R000.0183;22147 R000.0219;22192 R000.0184;22711 R000.0207;22766 R000.0185;22147 R000.0229;22192 R000.0186;22711 R000.0208;22766 R000.0187;22887 R000.0220;22926 R000.0188;23243 R000.0209;23291 R000.0189;23483 R000.0226;23508 R000.0190;23612 R000.0210;23633 R000.0191;23649 R000.0221;23672 R000.0192;23713 R000.0211;23761 R000.0193;23649 R000.0227;23672 R000.0194;23713 R000.0212;23761 R000.0195;23792 R000.0222;23826 R000.0196;23860 R000.0213;23902 R000.0197"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.DegreeTransfer.More.x4_633_5 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00330 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1774703) 67108864, degreeTerms% "00330 1;00331 -1;01884 -1;02443 -1;02570 -1;02824 -1;02646 -1;02947 -1;03128 -1;03374 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00331 P001.0481;01884 P001.0537;02443 P001.0527;02570 P001.0573;02824 P001.0528;02646 P001.0536;02947 P001.0529;03128 P001.0534;03374 P001.0530"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses15 row15 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows03328
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03344

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00330 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (168401) 33554432, degreeTerms% "00330 1;00350 -1;00909 -1;02443 -1;01485 -1;02824 -1;01559 -1;02947 -1;02310 -1;03374 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00350 P001.0481;00909 P001.0523;01485 P001.0524;01559 P001.0525;02310 P001.0526;02443 P001.0527;02824 P001.0528;02947 P001.0529;03374 P001.0530"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00330 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (681423) 67108864, degreeTerms% "00330 1;00340 -1;01143 -1;02570 -1;01485 -1;02824 -1;02067 -1;03128 -1;02310 -1;03374 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00340 P001.0481;01143 P001.0572;01485 P001.0524;02067 P001.0532;02310 P001.0526;02570 P001.0573;02824 P001.0528;03128 P001.0534;03374 P001.0530"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00330 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-134685) 33554432, degreeTerms% "00330 1;00334 -1;01185 -1;02646 -1;01559 -1;02947 -1;02067 -1;03128 -1;02310 -1;03374 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00334 P001.0481;01185 P001.0535;01559 P001.0525;02067 P001.0532;02310 P001.0526;02646 P001.0536;02947 P001.0529;03128 P001.0534;03374 P001.0530"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01879 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (33077) 2097152, degreeTerms% "01879 1;01884 -1;04508 -1;06093 -1;06234 -1;08683 -1;06255 -1;08697 -1;09117 -1;12048 -1;12295 -1;12345 -1;12524 -1;12603 -1;12552 -1;12681 -1;12977 -1;13336 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01884 P002.0921;04508 P002.0922;06093 P002.0923;06234 P002.0924;08683 P002.0925;06255 P002.0926;08697 P002.0927;09117 P002.0928;12048 P002.0929;12295 P002.0955;12345 P002.0931;12524 P002.0932;12603 P002.0933;12552 P002.0934;12681 P002.0935;12977 P002.0936;13336 P002.0937"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01879 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1155081) 67108864, degreeTerms% "01879 1;01883 -1;04762 -1;06093 -1;07106 -1;08683 -1;07139 -1;08697 -1;11958 -1;12048 -1;07228 -1;12345 -1;09815 -1;12603 -1;09913 -1;12681 -1;13069 -1;13336 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01883 P002.0921;04762 P002.0938;06093 P002.0923;07106 P002.0939;08683 P002.0925;07139 P002.0940;08697 P002.0927;11958 P002.0941;12048 P002.0929;07228 P002.0942;12345 P002.0931;09815 P002.0943;12603 P002.0933;09913 P002.0944;12681 P002.0935;13069 P002.0945;13336 P002.0937"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01879 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-971825) 33554432, degreeTerms% "01879 1;01882 -1;05092 -1;06234 -1;07106 -1;08683 -1;08562 -1;09117 -1;11958 -1;12048 -1;09515 -1;12524 -1;09815 -1;12603 -1;12760 -1;12977 -1;13069 -1;13336 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01882 P002.0921;05092 P002.0947;06234 P002.0924;07106 P002.0939;08683 P002.0925;08562 P002.0948;09117 P002.0928;11958 P002.0941;12048 P002.0929;09515 P002.0949;12524 P002.0932;09815 P002.0943;12603 P002.0933;12760 P002.0950;12977 P002.0936;13069 P002.0945;13336 P002.0937"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01879 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-220573) 8388608, degreeTerms% "01879 1;01881 -1;05190 -1;06255 -1;07139 -1;08697 -1;08562 -1;09117 -1;11958 -1;12048 -1;09543 -1;12552 -1;09913 -1;12681 -1;12760 -1;12977 -1;13069 -1;13336 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01881 P002.0921;05190 P002.0956;06255 P002.0926;07139 P002.0940;08697 P002.0927;08562 P002.0948;09117 P002.0928;11958 P002.0941;12048 P002.0929;09543 P002.0952;12552 P002.0934;09913 P002.0944;12681 P002.0935;12760 P002.0950;12977 P002.0936;13069 P002.0945;13336 P002.0937"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01879 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1856875) 67108864, degreeTerms% "01879 1;01880 -1;06039 -1;12295 -1;07228 -1;12345 -1;09515 -1;12524 -1;09815 -1;12603 -1;09543 -1;12552 -1;09913 -1;12681 -1;12760 -1;12977 -1;13069 -1;13336 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01880 P002.0921;06039 P002.0951;12295 P002.0955;07228 P002.0942;12345 P002.0931;09515 P002.0949;12524 P002.0932;09815 P002.0943;12603 P002.0933;09543 P002.0952;12552 P002.0934;09913 P002.0944;12681 P002.0935;12760 P002.0950;12977 P002.0936;13069 P002.0945;13336 P002.0937"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04503 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (3181679) 67108864, degreeTerms% "04503 1;04508 -1;16142 -1;16530 -1;16553 -1;17789 -1;16556 -1;17791 -1;17855 -1;21576 -1;21695 -2;22121 -2;22195 -2;22770 -2;22197 -2;22771 -2;22930 -2;23295 -2;23510 -1;23636 -1;23675 -1;23762 -1;23677 -1;23763 -1;23827 -1;23903 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04508 P002.0922;16142 R000.0166;16530 R000.0167;16553 R000.0168;17789 R000.0169;16556 R000.0170;17791 R000.0171;17855 R000.0172;21576 R000.0173;21695 R000.0174;22121 R000.0175;22195 R000.0176;22770 R000.0177;22197 R000.0178;22771 R000.0179;22930 R000.0180;23295 R000.0181;21695 R000.0182;22121 R000.0183;22195 R000.0184;22770 R000.0185;22197 R000.0186;22771 R000.0187;22930 R000.0188;23295 R000.0189;23510 R000.0190;23636 R000.0191;23675 R000.0192;23762 R000.0193;23677 R000.0194;23763 R000.0195;23827 R000.0196;23903 R000.0197"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.DegreeTransfer.More.x4_633_0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04503 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1598821) 67108864, degreeTerms% "04503 1;04507 -1;16400 -1;16530 -1;17734 -1;17789 -1;17735 -1;17791 -1;21560 -1;21576 -1;22084 -2;22121 -2;22715 -2;22770 -2;22716 -2;22771 -2;23247 -2;23295 -2;23615 -1;23636 -1;23714 -1;23762 -1;23715 -1;23763 -1;23861 -1;23903 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04507 P002.0922;16400 R000.0198;16530 R000.0167;17734 R000.0199;17789 R000.0169;17735 R000.0200;17791 R000.0171;21560 R000.0201;21576 R000.0173;22084 R000.0202;22121 R000.0175;22715 R000.0203;22770 R000.0177;22716 R000.0204;22771 R000.0179;23247 R000.0205;23295 R000.0181;22084 R000.0206;22121 R000.0183;22715 R000.0207;22770 R000.0185;22716 R000.0208;22771 R000.0187;23247 R000.0209;23295 R000.0189;23615 R000.0210;23636 R000.0191;23714 R000.0211;23762 R000.0193;23715 R000.0212;23763 R000.0195;23861 R000.0213;23903 R000.0197"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.DegreeTransfer.More.x4_633_1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04503 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-163443) 8388608, degreeTerms% "04503 1;04506 -1;16417 -1;16553 -1;17734 -1;17789 -1;17770 -1;17855 -1;21560 -1;21576 -1;22150 -2;22195 -2;22715 -2;22770 -2;22891 -2;22930 -2;23247 -2;23295 -2;23652 -1;23675 -1;23714 -1;23762 -1;23793 -1;23827 -1;23861 -1;23903 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04506 P002.0922;16417 R000.0215;16553 R000.0168;17734 R000.0199;17789 R000.0169;17770 R000.0216;17855 R000.0172;21560 R000.0201;21576 R000.0173;22150 R000.0217;22195 R000.0176;22715 R000.0203;22770 R000.0177;22891 R000.0218;22930 R000.0180;23247 R000.0205;23295 R000.0181;22150 R000.0219;22195 R000.0184;22715 R000.0207;22770 R000.0185;22891 R000.0220;22930 R000.0188;23247 R000.0209;23295 R000.0189;23652 R000.0221;23675 R000.0192;23714 R000.0211;23762 R000.0193;23793 R000.0222;23827 R000.0196;23861 R000.0213;23903 R000.0197"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.DegreeTransfer.More.x4_633_2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04503 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-351263) 67108864, degreeTerms% "04503 1;04505 -1;16420 -1;16556 -1;17735 -1;17791 -1;17770 -1;17855 -1;21560 -1;21576 -1;22152 -2;22197 -2;22716 -2;22771 -2;22891 -2;22930 -2;23247 -2;23295 -2;23654 -1;23677 -1;23715 -1;23763 -1;23793 -1;23827 -1;23861 -1;23903 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04505 P002.0922;16420 R000.0230;16556 R000.0170;17735 R000.0200;17791 R000.0171;17770 R000.0216;17855 R000.0172;21560 R000.0201;21576 R000.0173;22152 R000.0225;22197 R000.0178;22716 R000.0204;22771 R000.0179;22891 R000.0218;22930 R000.0180;23247 R000.0205;23295 R000.0181;22152 R000.0229;22197 R000.0186;22716 R000.0208;22771 R000.0187;22891 R000.0220;22930 R000.0188;23247 R000.0209;23295 R000.0189;23654 R000.0227;23677 R000.0194;23715 R000.0212;23763 R000.0195;23793 R000.0222;23827 R000.0196;23861 R000.0213;23903 R000.0197"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.DegreeTransfer.More.x4_633_3 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04503 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-879895) 33554432, degreeTerms% "04503 1;04504 -1;21630 -1;21695 -1;22084 -1;22121 -1;22150 -1;22195 -1;22715 -1;22770 -1;22152 -1;22197 -1;22716 -1;22771 -1;22891 -1;22930 -1;23247 -1;23295 -1;23485 -1;23510 -1;23615 -1;23636 -1;23652 -1;23675 -1;23714 -1;23762 -1;23654 -1;23677 -1;23715 -1;23763 -1;23793 -1;23827 -1;23861 -1;23903 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04504 R000.0223;21630 R000.0224;21695 R000.0174;22084 R000.0202;22121 R000.0175;22150 R000.0217;22195 R000.0176;22715 R000.0203;22770 R000.0177;22152 R000.0225;22197 R000.0178;22716 R000.0204;22771 R000.0179;22891 R000.0218;22930 R000.0180;23247 R000.0205;23295 R000.0181;23485 R000.0226;23510 R000.0190;23615 R000.0210;23636 R000.0191;23652 R000.0221;23675 R000.0192;23714 R000.0211;23762 R000.0193;23654 R000.0227;23677 R000.0194;23715 R000.0212;23763 R000.0195;23793 R000.0222;23827 R000.0196;23861 R000.0213;23903 R000.0197"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.DegreeTransfer.More.x4_633_4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-879895) 33554432, degreeTerms% "04503 1;04504 -1;21630 -1;21695 -1;22084 -1;22121 -1;22150 -1;22195 -1;22715 -1;22770 -1;22152 -1;22197 -1;22716 -1;22771 -1;22891 -1;22930 -1;23247 -1;23295 -1;23485 -1;23510 -1;23615 -1;23636 -1;23652 -1;23675 -1;23714 -1;23762 -1;23654 -1;23677 -1;23715 -1;23763 -1;23793 -1;23827 -1;23861 -1;23903 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00424 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-59555) 33554432, degreeTerms% "00424 1;00425 -1;01900 -1;02487 -1;02680 -2;02984 -2;03248 -1;03494 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00425 P001.0481;01900 P001.0537;02487 P001.0577;02680 P001.0573;02984 P001.0528;02680 P001.0536;02984 P001.0570;03248 P001.0534;03494 P001.0530"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00424 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (2869) 262144, degreeTerms% "00424 1;00437 -1;00974 -1;02487 -1;01638 -2;02984 -2;02374 -1;03494 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00437 P001.0481;00974 P001.0523;01638 P001.0524;01638 P001.0525;02374 P001.0526;02487 P001.0577;02984 P001.0528;02984 P001.0570;03494 P001.0530"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows03344
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03360

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00424 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (2694389) 67108864, degreeTerms% "00424 1;00428 -1;01222 -1;02680 -1;01638 -1;02984 -1;02167 -1;03248 -1;02374 -1;03494 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00428 P001.0571;01222 P001.0531;01638 P001.0524;02167 P001.0532;02374 P001.0526;02680 P001.0573;02984 P001.0528;03248 P001.0534;03494 P001.0530"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (2694389) 67108864, degreeTerms% "00424 1;00428 -1;01222 -1;02680 -1;01638 -1;02984 -1;02167 -1;03248 -1;02374 -1;03494 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01896 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-4575327) 67108864, degreeTerms% "01896 1;01900 -1;04513 -1;06105 -1;06241 -2;08711 -2;09110 -1;12061 -1;12325 -1;12387 -1;12562 -2;12692 -2;12983 -1;13342 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01900 P002.0921;04513 P002.0922;06105 P002.0923;06241 P002.0924;08711 P002.0925;06241 P002.0926;08711 P002.0927;09110 P002.0928;12061 P002.0929;12325 P002.0955;12387 P002.0931;12562 P002.0932;12692 P002.0933;12562 P002.0934;12692 P002.0935;12983 P002.0936;13342 P002.0937"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01896 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-176425) 8388608, degreeTerms% "01896 1;01899 -1;04780 -1;06105 -1;07146 -2;08711 -2;11964 -1;12061 -1;07271 -1;12387 -1;09927 -2;12692 -2;13122 -1;13342 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01899 P002.0921;04780 P002.0938;06105 P002.0923;07146 P002.0939;08711 P002.0925;07146 P002.0940;08711 P002.0927;11964 P002.0941;12061 P002.0929;07271 P002.0942;12387 P002.0931;09927 P002.0943;12692 P002.0933;09927 P002.0944;12692 P002.0935;13122 P002.0945;13342 P002.0937"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01896 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-40193) 8388608, degreeTerms% "01896 1;01898 -1;05127 -1;06241 -1;07146 -1;08711 -1;08555 -1;09110 -1;11964 -1;12061 -1;09555 -1;12562 -1;09927 -1;12692 -1;12813 -1;12983 -1;13122 -1;13342 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01898 P002.0946;05127 P002.0947;06241 P002.0924;07146 P002.0939;08711 P002.0925;08555 P002.0948;09110 P002.0928;11964 P002.0941;12061 P002.0929;09555 P002.0949;12562 P002.0932;09927 P002.0943;12692 P002.0933;12813 P002.0950;12983 P002.0936;13122 P002.0945;13342 P002.0937"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-40193) 8388608, degreeTerms% "01896 1;01898 -1;05127 -1;06241 -1;07146 -1;08711 -1;08555 -1;09110 -1;11964 -1;12061 -1;09555 -1;12562 -1;09927 -1;12692 -1;12813 -1;12983 -1;13122 -1;13342 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01896 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2746689) 67108864, degreeTerms% "01896 1;01897 -1;06059 -1;12325 -1;07271 -1;12387 -1;09555 -2;12562 -2;09927 -2;12692 -2;12813 -1;12983 -1;13122 -1;13342 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01897 P002.0921;06059 P002.0951;12325 P002.0955;07271 P002.0942;12387 P002.0931;09555 P002.0949;12562 P002.0932;09927 P002.0943;12692 P002.0933;09555 P002.0952;12562 P002.0934;09927 P002.0944;12692 P002.0935;12813 P002.0950;12983 P002.0936;13122 P002.0945;13342 P002.0937"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04509 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (143303) 16777216, degreeTerms% "04509 1;04513 -1;16143 -1;16532 -1;16554 -2;17793 -2;17854 -1;21578 -1;21696 -2;22122 -2;22196 -4;22772 -4;22929 -2;23296 -2;23511 -1;23637 -1;23676 -2;23764 -2;23828 -1;23904 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04513 P002.0922;16143 R000.0166;16532 R000.0167;16554 R000.0168;17793 R000.0169;16554 R000.0170;17793 R000.0171;17854 R000.0172;21578 R000.0173;21696 R000.0174;22122 R000.0175;22196 R000.0176;22772 R000.0177;22196 R000.0178;22772 R000.0179;22929 R000.0180;23296 R000.0181;21696 R000.0182;22122 R000.0183;22196 R000.0184;22772 R000.0185;22196 R000.0186;22772 R000.0187;22929 R000.0188;23296 R000.0189;23511 R000.0190;23637 R000.0191;23676 R000.0192;23764 R000.0193;23676 R000.0194;23764 R000.0195;23828 R000.0196;23904 R000.0197"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.DegreeTransfer.More.x4_633_0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04509 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-146493) 33554432, degreeTerms% "04509 1;04512 -1;16402 -1;16532 -1;17736 -2;17793 -2;21561 -1;21578 -1;22085 -2;22122 -2;22717 -4;22772 -4;23248 -2;23296 -2;23616 -1;23637 -1;23716 -2;23764 -2;23862 -1;23904 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04512 P002.0922;16402 R000.0198;16532 R000.0167;17736 R000.0199;17793 R000.0169;17736 R000.0200;17793 R000.0171;21561 R000.0201;21578 R000.0173;22085 R000.0202;22122 R000.0175;22717 R000.0203;22772 R000.0177;22717 R000.0204;22772 R000.0179;23248 R000.0205;23296 R000.0181;22085 R000.0206;22122 R000.0183;22717 R000.0207;22772 R000.0185;22717 R000.0208;22772 R000.0187;23248 R000.0209;23296 R000.0189;23616 R000.0210;23637 R000.0191;23716 R000.0211;23764 R000.0193;23716 R000.0212;23764 R000.0195;23862 R000.0213;23904 R000.0197"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.DegreeTransfer.More.x4_633_1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04509 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-486311) 67108864, degreeTerms% "04509 1;04511 -1;16418 -1;16554 -1;17736 -1;17793 -1;17769 -1;17854 -1;21561 -1;21578 -1;22151 -2;22196 -2;22717 -2;22772 -2;22890 -2;22929 -2;23248 -2;23296 -2;23653 -1;23676 -1;23716 -1;23764 -1;23794 -1;23828 -1;23862 -1;23904 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04511 R000.0214;16418 R000.0215;16554 R000.0168;17736 R000.0199;17793 R000.0169;17769 R000.0216;17854 R000.0172;21561 R000.0201;21578 R000.0173;22151 R000.0217;22196 R000.0176;22717 R000.0203;22772 R000.0177;22890 R000.0218;22929 R000.0180;23248 R000.0205;23296 R000.0181;22151 R000.0219;22196 R000.0184;22717 R000.0207;22772 R000.0185;22890 R000.0220;22929 R000.0188;23248 R000.0209;23296 R000.0189;23653 R000.0221;23676 R000.0192;23716 R000.0211;23764 R000.0193;23794 R000.0222;23828 R000.0196;23862 R000.0213;23904 R000.0197"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.DegreeTransfer.More.x4_633_2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-486311) 67108864, degreeTerms% "04509 1;04511 -1;16418 -1;16554 -1;17736 -1;17793 -1;17769 -1;17854 -1;21561 -1;21578 -1;22151 -2;22196 -2;22717 -2;22772 -2;22890 -2;22929 -2;23248 -2;23296 -2;23653 -1;23676 -1;23716 -1;23764 -1;23794 -1;23828 -1;23862 -1;23904 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04509 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-452457) 33554432, degreeTerms% "04509 1;04510 -1;21631 -1;21696 -1;22085 -1;22122 -1;22151 -2;22196 -2;22717 -2;22772 -2;22890 -1;22929 -1;23248 -1;23296 -1;23486 -1;23511 -1;23616 -1;23637 -1;23653 -2;23676 -2;23716 -2;23764 -2;23794 -1;23828 -1;23862 -1;23904 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04510 R000.0223;21631 R000.0224;21696 R000.0174;22085 R000.0202;22122 R000.0175;22151 R000.0217;22196 R000.0176;22717 R000.0203;22772 R000.0177;22151 R000.0225;22196 R000.0178;22717 R000.0204;22772 R000.0179;22890 R000.0218;22929 R000.0180;23248 R000.0205;23296 R000.0181;23486 R000.0226;23511 R000.0190;23616 R000.0210;23637 R000.0191;23653 R000.0221;23676 R000.0192;23716 R000.0211;23764 R000.0193;23653 R000.0227;23676 R000.0194;23716 R000.0212;23764 R000.0195;23794 R000.0222;23828 R000.0196;23862 R000.0213;23904 R000.0197"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.DegreeTransfer.More.x4_633_4 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-452457) 33554432, degreeTerms% "04509 1;04510 -1;21631 -1;21696 -1;22085 -1;22122 -1;22151 -2;22196 -2;22717 -2;22772 -2;22890 -1;22929 -1;23248 -1;23296 -1;23486 -1;23511 -1;23616 -1;23637 -1;23653 -2;23676 -2;23716 -2;23764 -2;23794 -1;23828 -1;23862 -1;23904 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01912 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1010831) 16777216, degreeTerms% "01912 1;01916 -1;04519 -1;06142 -1;06304 -2;08767 -2;09129 -1;12066 -1;12291 -1;12438 -1;12572 -2;12740 -2;12989 -1;13348 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01916 P002.0921;04519 P002.0922;06142 P002.0923;06304 P002.0924;08767 P002.0925;06304 P002.0926;08767 P002.0927;09129 P002.0928;12066 P002.0929;12291 P002.0930;12438 P002.0931;12572 P002.0953;12740 P002.0957;12572 P002.0954;12740 P002.0958;12989 P002.0936;13348 P002.0937"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01912 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-271845) 33554432, degreeTerms% "01912 1;01915 -1;04838 -1;06142 -1;07212 -2;08767 -2;11969 -1;12066 -1;07277 -1;12438 -1;10046 -2;12740 -2;13128 -1;13348 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01915 P002.0921;04838 P002.0938;06142 P002.0923;07212 P002.0939;08767 P002.0925;07212 P002.0940;08767 P002.0927;11969 P002.0941;12066 P002.0929;07277 P002.0942;12438 P002.0931;10046 P002.0943;12740 P002.0957;10046 P002.0944;12740 P002.0958;13128 P002.0945;13348 P002.0937"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01912 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-82853) 16777216, degreeTerms% "01912 1;01914 -1;05197 -1;06304 -1;07212 -1;08767 -1;08575 -1;09129 -1;11969 -1;12066 -1;09603 -1;12572 -1;10046 -1;12740 -1;12819 -1;12989 -1;13128 -1;13348 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01914 P002.0946;05197 P002.0947;06304 P002.0924;07212 P002.0939;08767 P002.0925;08575 P002.0948;09129 P002.0928;11969 P002.0941;12066 P002.0929;09603 P003.0960;12572 P002.0953;10046 P002.0943;12740 P002.0957;12819 P002.0950;12989 P002.0936;13128 P002.0945;13348 P002.0937"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows03360
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03376

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01912 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-82853) 16777216, degreeTerms% "01912 1;01914 -1;05197 -1;06304 -1;07212 -1;08767 -1;08575 -1;09129 -1;11969 -1;12066 -1;09603 -1;12572 -1;10046 -1;12740 -1;12819 -1;12989 -1;13128 -1;13348 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01914 P002.0946;05197 P002.0947;06304 P002.0924;07212 P002.0939;08767 P002.0925;08575 P002.0948;09129 P002.0928;11969 P002.0941;12066 P002.0929;09603 P003.0960;12572 P002.0953;10046 P002.0943;12740 P002.0957;12819 P002.0950;12989 P002.0936;13128 P002.0945;13348 P002.0937"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01912 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-554407) 8388608, degreeTerms% "01912 1;01913 -1;05970 -1;12291 -1;07277 -1;12438 -1;09603 -2;12572 -2;10046 -2;12740 -2;12819 -1;12989 -1;13128 -1;13348 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01913 P002.0921;05970 P002.0951;12291 P002.0930;07277 P002.0942;12438 P002.0931;09603 P003.0960;12572 P002.0953;10046 P002.0943;12740 P002.0957;09603 P003.0962;12572 P002.0954;10046 P002.0944;12740 P002.0958;12819 P002.0950;12989 P002.0936;13128 P002.0945;13348 P002.0937"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04514 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-393061) 33554432, degreeTerms% "04514 1;04519 -1;16144 -1;16538 -1;16563 -2;17801 -2;17857 -1;21579 -1;21685 -1;22123 -1;22198 -2;22773 -2;22931 -1;23297 -1;21697 -1;22129 -1;22205 -2;22781 -2;22937 -1;23304 -1;23512 -1;23638 -1;23678 -2;23765 -2;23829 -1;23905 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04519 P002.0922;16144 R000.0166;16538 R000.0167;16563 R000.0168;17801 R000.0169;16563 R000.0170;17801 R000.0171;17857 R000.0172;21579 R000.0173;21685 R000.0174;22123 R000.0175;22198 R000.0176;22773 R000.0177;22198 R000.0178;22773 R000.0179;22931 R000.0180;23297 R000.0181;21697 R000.0182;22129 R000.0183;22205 R000.0184;22781 R000.0185;22205 R000.0186;22781 R000.0187;22937 R000.0188;23304 R000.0189;23512 R000.0190;23638 R000.0191;23678 R000.0192;23765 R000.0193;23678 R000.0194;23765 R000.0195;23829 R000.0196;23905 R000.0197"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.DegreeTransfer.More.x4_633_0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04514 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2282857) 33554432, degreeTerms% "04514 1;04518 -1;16403 -1;16538 -1;17737 -2;17801 -2;21562 -1;21579 -1;22086 -1;22123 -1;22718 -2;22773 -2;23249 -1;23297 -1;22092 -1;22129 -1;22726 -2;22781 -2;23256 -1;23304 -1;23617 -1;23638 -1;23717 -2;23765 -2;23863 -1;23905 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04518 P002.0922;16403 R000.0198;16538 R000.0167;17737 R000.0199;17801 R000.0169;17737 R000.0200;17801 R000.0171;21562 R000.0201;21579 R000.0173;22086 R000.0202;22123 R000.0175;22718 R000.0203;22773 R000.0177;22718 R000.0204;22773 R000.0179;23249 R000.0205;23297 R000.0181;22092 R000.0206;22129 R000.0183;22726 R000.0207;22781 R000.0185;22726 R000.0208;22781 R000.0187;23256 R000.0209;23304 R000.0189;23617 R000.0210;23638 R000.0191;23717 R000.0211;23765 R000.0193;23717 R000.0212;23765 R000.0195;23863 R000.0213;23905 R000.0197"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.DegreeTransfer.More.x4_633_1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04514 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (461087) 16777216, degreeTerms% "04514 1;04517 -1;16421 -1;16563 -1;17737 -1;17801 -1;17772 -1;17857 -1;21562 -1;21579 -1;22153 -1;22198 -1;22718 -1;22773 -1;22892 -1;22931 -1;23249 -1;23297 -1;22160 -1;22205 -1;22726 -1;22781 -1;22898 -1;22937 -1;23256 -1;23304 -1;23655 -1;23678 -1;23717 -1;23765 -1;23795 -1;23829 -1;23863 -1;23905 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04517 R000.0214;16421 R000.0215;16563 R000.0168;17737 R000.0199;17801 R000.0169;17772 R000.0216;17857 R000.0172;21562 R000.0201;21579 R000.0173;22153 R000.0217;22198 R000.0176;22718 R000.0203;22773 R000.0177;22892 R000.0218;22931 R000.0180;23249 R000.0205;23297 R000.0181;22160 R000.0219;22205 R000.0184;22726 R000.0207;22781 R000.0185;22898 R000.0220;22937 R000.0188;23256 R000.0209;23304 R000.0189;23655 R000.0221;23678 R000.0192;23717 R000.0211;23765 R000.0193;23795 R000.0222;23829 R000.0196;23863 R000.0213;23905 R000.0197"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.DegreeTransfer.More.x4_633_2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (461087) 16777216, degreeTerms% "04514 1;04517 -1;16421 -1;16563 -1;17737 -1;17801 -1;17772 -1;17857 -1;21562 -1;21579 -1;22153 -1;22198 -1;22718 -1;22773 -1;22892 -1;22931 -1;23249 -1;23297 -1;22160 -1;22205 -1;22726 -1;22781 -1;22898 -1;22937 -1;23256 -1;23304 -1;23655 -1;23678 -1;23717 -1;23765 -1;23795 -1;23829 -1;23863 -1;23905 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04514 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-4648497) 67108864, degreeTerms% "04514 1;04516 -1;21621 -1;21685 -1;22086 -1;22123 -1;22153 -2;22198 -2;22718 -2;22773 -2;22892 -1;22931 -1;23249 -1;23297 -1;23487 -1;23512 -1;23617 -1;23638 -1;23655 -2;23678 -2;23717 -2;23765 -2;23795 -1;23829 -1;23863 -1;23905 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04516 P002.0922;21621 R000.0224;21685 R000.0174;22086 R000.0202;22123 R000.0175;22153 R000.0217;22198 R000.0176;22718 R000.0203;22773 R000.0177;22153 R000.0225;22198 R000.0178;22718 R000.0204;22773 R000.0179;22892 R000.0218;22931 R000.0180;23249 R000.0205;23297 R000.0181;23487 R000.0226;23512 R000.0190;23617 R000.0210;23638 R000.0191;23655 R000.0221;23678 R000.0192;23717 R000.0211;23765 R000.0193;23655 R000.0227;23678 R000.0194;23717 R000.0212;23765 R000.0195;23795 R000.0222;23829 R000.0196;23863 R000.0213;23905 R000.0197"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.DegreeTransfer.More.x4_633_4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04514 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-441065) 16777216, degreeTerms% "04514 1;04515 -1;21632 -1;21697 -1;22092 -1;22129 -1;22160 -2;22205 -2;22726 -2;22781 -2;22898 -1;22937 -1;23256 -1;23304 -1;23487 -1;23512 -1;23617 -1;23638 -1;23655 -2;23678 -2;23717 -2;23765 -2;23795 -1;23829 -1;23863 -1;23905 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04515 P002.0922;21632 R000.0228;21697 R000.0182;22092 R000.0206;22129 R000.0183;22160 R000.0219;22205 R000.0184;22726 R000.0207;22781 R000.0185;22160 R000.0229;22205 R000.0186;22726 R000.0208;22781 R000.0187;22898 R000.0220;22937 R000.0188;23256 R000.0209;23304 R000.0189;23487 R000.0226;23512 R000.0190;23617 R000.0210;23638 R000.0191;23655 R000.0221;23678 R000.0192;23717 R000.0211;23765 R000.0193;23655 R000.0227;23678 R000.0194;23717 R000.0212;23765 R000.0195;23795 R000.0222;23829 R000.0196;23863 R000.0213;23905 R000.0197"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.DegreeTransfer.More.x4_633_5 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04520 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-3518695) 67108864, degreeTerms% "04520 1;04524 -1;16145 -1;16539 -1;16564 -2;17802 -2;17858 -1;21580 -1;21688 -2;22124 -2;22199 -4;22774 -4;22932 -2;23298 -2;23513 -1;23639 -1;23679 -2;23766 -2;23830 -1;23906 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04524 P002.0922;16145 R000.0166;16539 R000.0167;16564 R000.0168;17802 R000.0169;16564 R000.0170;17802 R000.0171;17858 R000.0172;21580 R000.0173;21688 R000.0174;22124 R000.0175;22199 R000.0176;22774 R000.0177;22199 R000.0178;22774 R000.0179;22932 R000.0180;23298 R000.0181;21688 R000.0182;22124 R000.0183;22199 R000.0184;22774 R000.0185;22199 R000.0186;22774 R000.0187;22932 R000.0188;23298 R000.0189;23513 R000.0190;23639 R000.0191;23679 R000.0192;23766 R000.0193;23679 R000.0194;23766 R000.0195;23830 R000.0196;23906 R000.0197"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.DegreeTransfer.More.x4_633_0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04520 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (347325) 33554432, degreeTerms% "04520 1;04523 -1;16404 -1;16539 -1;17738 -2;17802 -2;21563 -1;21580 -1;22087 -2;22124 -2;22719 -4;22774 -4;23250 -2;23298 -2;23618 -1;23639 -1;23718 -2;23766 -2;23864 -1;23906 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04523 P002.0922;16404 R000.0198;16539 R000.0167;17738 R000.0199;17802 R000.0169;17738 R000.0200;17802 R000.0171;21563 R000.0201;21580 R000.0173;22087 R000.0202;22124 R000.0175;22719 R000.0203;22774 R000.0177;22719 R000.0204;22774 R000.0179;23250 R000.0205;23298 R000.0181;22087 R000.0206;22124 R000.0183;22719 R000.0207;22774 R000.0185;22719 R000.0208;22774 R000.0187;23250 R000.0209;23298 R000.0189;23618 R000.0210;23639 R000.0191;23718 R000.0211;23766 R000.0193;23718 R000.0212;23766 R000.0195;23864 R000.0213;23906 R000.0197"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.DegreeTransfer.More.x4_633_1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04520 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1269079) 67108864, degreeTerms% "04520 1;04522 -1;16422 -1;16564 -1;17738 -1;17802 -1;17773 -1;17858 -1;21563 -1;21580 -1;22154 -2;22199 -2;22719 -2;22774 -2;22893 -2;22932 -2;23250 -2;23298 -2;23656 -1;23679 -1;23718 -1;23766 -1;23796 -1;23830 -1;23864 -1;23906 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04522 R000.0214;16422 R000.0215;16564 R000.0168;17738 R000.0199;17802 R000.0169;17773 R000.0216;17858 R000.0172;21563 R000.0201;21580 R000.0173;22154 R000.0217;22199 R000.0176;22719 R000.0203;22774 R000.0177;22893 R000.0218;22932 R000.0180;23250 R000.0205;23298 R000.0181;22154 R000.0219;22199 R000.0184;22719 R000.0207;22774 R000.0185;22893 R000.0220;22932 R000.0188;23250 R000.0209;23298 R000.0189;23656 R000.0221;23679 R000.0192;23718 R000.0211;23766 R000.0193;23796 R000.0222;23830 R000.0196;23864 R000.0213;23906 R000.0197"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.DegreeTransfer.More.x4_633_2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-1269079) 67108864, degreeTerms% "04520 1;04522 -1;16422 -1;16564 -1;17738 -1;17802 -1;17773 -1;17858 -1;21563 -1;21580 -1;22154 -2;22199 -2;22719 -2;22774 -2;22893 -2;22932 -2;23250 -2;23298 -2;23656 -1;23679 -1;23718 -1;23766 -1;23796 -1;23830 -1;23864 -1;23906 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04520 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (932375) 67108864, degreeTerms% "04520 1;04521 -1;21623 -1;21688 -1;22087 -1;22124 -1;22154 -2;22199 -2;22719 -2;22774 -2;22893 -1;22932 -1;23250 -1;23298 -1;23488 -1;23513 -1;23618 -1;23639 -1;23656 -2;23679 -2;23718 -2;23766 -2;23796 -1;23830 -1;23864 -1;23906 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04521 R000.0223;21623 R000.0224;21688 R000.0174;22087 R000.0202;22124 R000.0175;22154 R000.0217;22199 R000.0176;22719 R000.0203;22774 R000.0177;22154 R000.0225;22199 R000.0178;22719 R000.0204;22774 R000.0179;22893 R000.0218;22932 R000.0180;23250 R000.0205;23298 R000.0181;23488 R000.0226;23513 R000.0190;23618 R000.0210;23639 R000.0191;23656 R000.0221;23679 R000.0192;23718 R000.0211;23766 R000.0193;23656 R000.0227;23679 R000.0194;23718 R000.0212;23766 R000.0195;23796 R000.0222;23830 R000.0196;23864 R000.0213;23906 R000.0197"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.DegreeTransfer.More.x4_633_4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (932375) 67108864, degreeTerms% "04520 1;04521 -1;21623 -1;21688 -1;22087 -1;22124 -1;22154 -2;22199 -2;22719 -2;22774 -2;22893 -1;22932 -1;23250 -1;23298 -1;23488 -1;23513 -1;23618 -1;23639 -1;23656 -2;23679 -2;23718 -2;23766 -2;23796 -1;23830 -1;23864 -1;23906 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01932 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1325385) 16777216, degreeTerms% "01932 1;01937 -1;04531 -1;06149 -1;06311 -1;08774 -1;06332 -1;08788 -1;09141 -1;12078 -1;12312 -1;12369 -1;12542 -1;12642 -1;12584 -1;12731 -1;12996 -1;13355 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01937 P002.0921;04531 P002.0922;06149 P002.0923;06311 P002.0924;08774 P002.0925;06332 P002.0926;08788 P002.0927;09141 P002.0928;12078 P002.0929;12312 P002.0955;12369 P002.0931;12542 P003.0963;12642 P002.0933;12584 P002.0934;12731 P002.0935;12996 P002.0936;13355 P002.0937"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01932 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2714211) 67108864, degreeTerms% "01932 1;01936 -1;04807 -1;06149 -1;07126 -1;08774 -1;07186 -1;08788 -1;11975 -1;12078 -1;07235 -1;12369 -1;09850 -1;12642 -1;09976 -1;12731 -1;13083 -1;13355 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01936 P002.0921;04807 P002.0938;06149 P002.0923;07126 P002.0939;08774 P002.0925;07186 P002.0940;08788 P002.0927;11975 P002.0941;12078 P002.0929;07235 P002.0942;12369 P002.0931;09850 P002.0943;12642 P002.0933;09976 P002.0944;12731 P002.0935;13083 P002.0945;13355 P002.0937"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows03376
end
end

/- ENReplay.Batches.Degree.B0053 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows03392

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01932 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (501759) 16777216, degreeTerms% "01932 1;01935 -1;05099 -1;06311 -1;07126 -1;08774 -1;08588 -1;09141 -1;11975 -1;12078 -1;09530 -1;12542 -1;09850 -1;12642 -1;12774 -1;12996 -1;13083 -1;13355 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01935 P002.0921;05099 P002.0947;06311 P002.0924;07126 P002.0939;08774 P002.0925;08588 P002.0948;09141 P002.0928;11975 P002.0941;12078 P002.0929;09530 P003.0960;12542 P003.0963;09850 P002.0943;12642 P002.0933;12774 P002.0950;12996 P002.0936;13083 P002.0945;13355 P002.0937"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01932 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1771321) 67108864, degreeTerms% "01932 1;01934 -1;05204 -1;06332 -1;07186 -1;08788 -1;08588 -1;09141 -1;11975 -1;12078 -1;09595 -1;12584 -1;09976 -1;12731 -1;12774 -1;12996 -1;13083 -1;13355 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01934 P002.0921;05204 P002.0956;06332 P002.0926;07186 P002.0940;08788 P002.0927;08588 P002.0948;09141 P002.0928;11975 P002.0941;12078 P002.0929;09595 P002.0952;12584 P002.0934;09976 P002.0944;12731 P002.0935;12774 P002.0950;12996 P002.0936;13083 P002.0945;13355 P002.0937"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01932 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2346211) 16777216, degreeTerms% "01932 1;01933 -1;05982 -1;12312 -1;07235 -1;12369 -1;09530 -1;12542 -1;09850 -1;12642 -1;09595 -1;12584 -1;09976 -1;12731 -1;12774 -1;12996 -1;13083 -1;13355 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01933 P002.0921;05982 P002.0951;12312 P002.0955;07235 P002.0942;12369 P002.0931;09530 P003.0960;12542 P003.0963;09850 P002.0943;12642 P002.0933;09595 P002.0952;12584 P002.0934;09976 P002.0944;12731 P002.0935;12774 P002.0950;12996 P002.0936;13083 P002.0945;13355 P002.0937"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04525 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-5575895) 67108864, degreeTerms% "04525 1;04531 -1;16146 -1;16540 -1;16565 -1;17803 -1;16568 -1;17805 -1;17860 -1;21582 -1;21690 -1;22127 -1;22202 -1;22778 -1;22204 -1;22779 -1;22936 -1;23302 -1;21699 -1;22132 -1;22208 -1;22785 -1;22210 -1;22786 -1;22941 -1;23308 -1;23516 -1;23642 -1;23682 -1;23767 -1;23684 -1;23768 -1;23831 -1;23907 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04531 P002.0922;16146 R000.0166;16540 R000.0167;16565 R000.0168;17803 R000.0169;16568 R000.0170;17805 R000.0171;17860 R000.0172;21582 R000.0173;21690 R000.0174;22127 R000.0175;22202 R000.0176;22778 R000.0177;22204 R000.0178;22779 R000.0179;22936 R000.0180;23302 R000.0181;21699 R000.0182;22132 R000.0183;22208 R000.0184;22785 R000.0185;22210 R000.0186;22786 R000.0187;22941 R000.0188;23308 R000.0189;23516 R000.0190;23642 R000.0191;23682 R000.0192;23767 R000.0193;23684 R000.0194;23768 R000.0195;23831 R000.0196;23907 R000.0197"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.DegreeTransfer.More.x4_633_0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04525 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-992893) 67108864, degreeTerms% "04525 1;04530 -1;16405 -1;16540 -1;17739 -1;17803 -1;17740 -1;17805 -1;21564 -1;21582 -1;22090 -1;22127 -1;22723 -1;22778 -1;22724 -1;22779 -1;23254 -1;23302 -1;22095 -1;22132 -1;22730 -1;22785 -1;22731 -1;22786 -1;23260 -1;23308 -1;23621 -1;23642 -1;23719 -1;23767 -1;23720 -1;23768 -1;23865 -1;23907 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04530 P002.0922;16405 R000.0198;16540 R000.0167;17739 R000.0199;17803 R000.0169;17740 R000.0200;17805 R000.0171;21564 R000.0201;21582 R000.0173;22090 R000.0202;22127 R000.0175;22723 R000.0203;22778 R000.0177;22724 R000.0204;22779 R000.0179;23254 R000.0205;23302 R000.0181;22095 R000.0206;22132 R000.0183;22730 R000.0207;22785 R000.0185;22731 R000.0208;22786 R000.0187;23260 R000.0209;23308 R000.0189;23621 R000.0210;23642 R000.0191;23719 R000.0211;23767 R000.0193;23720 R000.0212;23768 R000.0195;23865 R000.0213;23907 R000.0197"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.DegreeTransfer.More.x4_633_1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04525 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2844525) 67108864, degreeTerms% "04525 1;04529 -1;16423 -1;16565 -1;17739 -1;17803 -1;17775 -1;17860 -1;21564 -1;21582 -1;22157 -1;22202 -1;22723 -1;22778 -1;22897 -1;22936 -1;23254 -1;23302 -1;22163 -1;22208 -1;22730 -1;22785 -1;22902 -1;22941 -1;23260 -1;23308 -1;23659 -1;23682 -1;23719 -1;23767 -1;23797 -1;23831 -1;23865 -1;23907 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04529 P002.0922;16423 R000.0215;16565 R000.0168;17739 R000.0199;17803 R000.0169;17775 R000.0216;17860 R000.0172;21564 R000.0201;21582 R000.0173;22157 R000.0217;22202 R000.0176;22723 R000.0203;22778 R000.0177;22897 R000.0218;22936 R000.0180;23254 R000.0205;23302 R000.0181;22163 R000.0219;22208 R000.0184;22730 R000.0207;22785 R000.0185;22902 R000.0220;22941 R000.0188;23260 R000.0209;23308 R000.0189;23659 R000.0221;23682 R000.0192;23719 R000.0211;23767 R000.0193;23797 R000.0222;23831 R000.0196;23865 R000.0213;23907 R000.0197"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.DegreeTransfer.More.x4_633_2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04525 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-739885) 67108864, degreeTerms% "04525 1;04528 -1;16426 -1;16568 -1;17740 -1;17805 -1;17775 -1;17860 -1;21564 -1;21582 -1;22159 -1;22204 -1;22724 -1;22779 -1;22897 -1;22936 -1;23254 -1;23302 -1;22165 -1;22210 -1;22731 -1;22786 -1;22902 -1;22941 -1;23260 -1;23308 -1;23661 -1;23684 -1;23720 -1;23768 -1;23797 -1;23831 -1;23865 -1;23907 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04528 P002.0922;16426 R000.0230;16568 R000.0170;17740 R000.0200;17805 R000.0171;17775 R000.0216;17860 R000.0172;21564 R000.0201;21582 R000.0173;22159 R000.0225;22204 R000.0178;22724 R000.0204;22779 R000.0179;22897 R000.0218;22936 R000.0180;23254 R000.0205;23302 R000.0181;22165 R000.0229;22210 R000.0186;22731 R000.0208;22786 R000.0187;22902 R000.0220;22941 R000.0188;23260 R000.0209;23308 R000.0189;23661 R000.0227;23684 R000.0194;23720 R000.0212;23768 R000.0195;23797 R000.0222;23831 R000.0196;23865 R000.0213;23907 R000.0197"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.DegreeTransfer.More.x4_633_3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04525 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1403005) 8388608, degreeTerms% "04525 1;04527 -1;21625 -1;21690 -1;22090 -1;22127 -1;22157 -1;22202 -1;22723 -1;22778 -1;22159 -1;22204 -1;22724 -1;22779 -1;22897 -1;22936 -1;23254 -1;23302 -1;23491 -1;23516 -1;23621 -1;23642 -1;23659 -1;23682 -1;23719 -1;23767 -1;23661 -1;23684 -1;23720 -1;23768 -1;23797 -1;23831 -1;23865 -1;23907 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04527 P002.0922;21625 R000.0224;21690 R000.0174;22090 R000.0202;22127 R000.0175;22157 R000.0217;22202 R000.0176;22723 R000.0203;22778 R000.0177;22159 R000.0225;22204 R000.0178;22724 R000.0204;22779 R000.0179;22897 R000.0218;22936 R000.0180;23254 R000.0205;23302 R000.0181;23491 R000.0226;23516 R000.0190;23621 R000.0210;23642 R000.0191;23659 R000.0221;23682 R000.0192;23719 R000.0211;23767 R000.0193;23661 R000.0227;23684 R000.0194;23720 R000.0212;23768 R000.0195;23797 R000.0222;23831 R000.0196;23865 R000.0213;23907 R000.0197"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.DegreeTransfer.More.x4_633_4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04525 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1076141) 8388608, degreeTerms% "04525 1;04526 -1;21634 -1;21699 -1;22095 -1;22132 -1;22163 -1;22208 -1;22730 -1;22785 -1;22165 -1;22210 -1;22731 -1;22786 -1;22902 -1;22941 -1;23260 -1;23308 -1;23491 -1;23516 -1;23621 -1;23642 -1;23659 -1;23682 -1;23719 -1;23767 -1;23661 -1;23684 -1;23720 -1;23768 -1;23797 -1;23831 -1;23865 -1;23907 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04526 P002.0922;21634 R000.0228;21699 R000.0182;22095 R000.0206;22132 R000.0183;22163 R000.0219;22208 R000.0184;22730 R000.0207;22785 R000.0185;22165 R000.0229;22210 R000.0186;22731 R000.0208;22786 R000.0187;22902 R000.0220;22941 R000.0188;23260 R000.0209;23308 R000.0189;23491 R000.0226;23516 R000.0190;23621 R000.0210;23642 R000.0191;23659 R000.0221;23682 R000.0192;23719 R000.0211;23767 R000.0193;23661 R000.0227;23684 R000.0194;23720 R000.0212;23768 R000.0195;23797 R000.0222;23831 R000.0196;23865 R000.0213;23907 R000.0197"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.DegreeTransfer.More.x4_633_5 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01949 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-4376103) 67108864, degreeTerms% "01949 1;01953 -1;04537 -1;06161 -1;06318 -2;08802 -2;09134 -1;12083 -1;12318 -1;12421 -1;12581 -2;12744 -2;13002 -1;13361 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01953 P002.0921;04537 P002.0922;06161 P002.0923;06318 P002.0924;08802 P002.0925;06318 P002.0926;08802 P002.0927;09134 P002.0928;12083 P002.0929;12318 P002.0930;12421 P002.0931;12581 P003.0963;12744 P002.0933;12581 P003.0964;12744 P002.0935;13002 P002.0936;13361 P002.0937"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01949 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-3642785) 67108864, degreeTerms% "01949 1;01952 -1;04844 -1;06161 -1;07206 -2;08802 -2;11981 -1;12083 -1;07288 -1;12421 -1;10025 -2;12744 -2;13132 -1;13361 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01952 P002.0921;04844 P002.0938;06161 P002.0923;07206 P002.0939;08802 P002.0925;07206 P002.0940;08802 P002.0927;11981 P002.0941;12083 P002.0929;07288 P002.0942;12421 P002.0931;10025 P002.0943;12744 P002.0933;10025 P002.0944;12744 P002.0935;13132 P002.0945;13361 P002.0937"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01949 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1075651) 33554432, degreeTerms% "01949 1;01951 -1;05134 -1;06318 -1;07206 -1;08802 -1;08581 -1;09134 -1;11981 -1;12083 -1;09589 -1;12581 -1;10025 -1;12744 -1;12823 -1;13002 -1;13132 -1;13361 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01951 P002.0946;05134 P002.0947;06318 P002.0924;07206 P002.0939;08802 P002.0925;08581 P002.0948;09134 P002.0928;11981 P002.0941;12083 P002.0929;09589 P003.0960;12581 P003.0963;10025 P002.0943;12744 P002.0933;12823 P002.0950;13002 P002.0936;13132 P002.0945;13361 P002.0937"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1075651) 33554432, degreeTerms% "01949 1;01951 -1;05134 -1;06318 -1;07206 -1;08802 -1;08581 -1;09134 -1;11981 -1;12083 -1;09589 -1;12581 -1;10025 -1;12744 -1;12823 -1;13002 -1;13132 -1;13361 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01949 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-419947) 16777216, degreeTerms% "01949 1;01950 -1;05995 -1;12318 -1;07288 -1;12421 -1;09589 -2;12581 -2;10025 -2;12744 -2;12823 -1;13002 -1;13132 -1;13361 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01950 P002.0921;05995 P002.0951;12318 P002.0930;07288 P002.0942;12421 P002.0931;09589 P003.0960;12581 P003.0963;10025 P002.0943;12744 P002.0933;09589 P003.0962;12581 P003.0964;10025 P002.0944;12744 P002.0935;12823 P002.0950;13002 P002.0936;13132 P002.0945;13361 P002.0937"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04532 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-700513) 67108864, degreeTerms% "04532 1;04537 -1;16147 -1;16542 -1;16566 -2;17807 -2;17859 -1;21583 -1;21691 -1;22128 -1;22203 -2;22780 -2;22935 -1;23303 -1;21700 -1;22133 -1;22209 -2;22787 -2;22940 -1;23309 -1;23517 -1;23643 -1;23683 -2;23769 -2;23832 -1;23908 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04537 P002.0922;16147 R000.0166;16542 R000.0167;16566 R000.0168;17807 R000.0169;16566 R000.0170;17807 R000.0171;17859 R000.0172;21583 R000.0173;21691 R000.0174;22128 R000.0175;22203 R000.0176;22780 R000.0177;22203 R000.0178;22780 R000.0179;22935 R000.0180;23303 R000.0181;21700 R000.0182;22133 R000.0183;22209 R000.0184;22787 R000.0185;22209 R000.0186;22787 R000.0187;22940 R000.0188;23309 R000.0189;23517 R000.0190;23643 R000.0191;23683 R000.0192;23769 R000.0193;23683 R000.0194;23769 R000.0195;23832 R000.0196;23908 R000.0197"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.DegreeTransfer.More.x4_633_0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04532 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (719643) 33554432, degreeTerms% "04532 1;04536 -1;16407 -1;16542 -1;17741 -2;17807 -2;21565 -1;21583 -1;22091 -1;22128 -1;22725 -2;22780 -2;23255 -1;23303 -1;22096 -1;22133 -1;22732 -2;22787 -2;23261 -1;23309 -1;23622 -1;23643 -1;23721 -2;23769 -2;23866 -1;23908 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04536 P002.0922;16407 R000.0198;16542 R000.0167;17741 R000.0199;17807 R000.0169;17741 R000.0200;17807 R000.0171;21565 R000.0201;21583 R000.0173;22091 R000.0202;22128 R000.0175;22725 R000.0203;22780 R000.0177;22725 R000.0204;22780 R000.0179;23255 R000.0205;23303 R000.0181;22096 R000.0206;22133 R000.0183;22732 R000.0207;22787 R000.0185;22732 R000.0208;22787 R000.0187;23261 R000.0209;23309 R000.0189;23622 R000.0210;23643 R000.0191;23721 R000.0211;23769 R000.0193;23721 R000.0212;23769 R000.0195;23866 R000.0213;23908 R000.0197"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.DegreeTransfer.More.x4_633_1 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows03392
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03408

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04532 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1157089) 67108864, degreeTerms% "04532 1;04535 -1;16424 -1;16566 -1;17741 -1;17807 -1;17774 -1;17859 -1;21565 -1;21583 -1;22158 -1;22203 -1;22725 -1;22780 -1;22896 -1;22935 -1;23255 -1;23303 -1;22164 -1;22209 -1;22732 -1;22787 -1;22901 -1;22940 -1;23261 -1;23309 -1;23660 -1;23683 -1;23721 -1;23769 -1;23798 -1;23832 -1;23866 -1;23908 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04535 R000.0214;16424 R000.0215;16566 R000.0168;17741 R000.0199;17807 R000.0169;17774 R000.0216;17859 R000.0172;21565 R000.0201;21583 R000.0173;22158 R000.0217;22203 R000.0176;22725 R000.0203;22780 R000.0177;22896 R000.0218;22935 R000.0180;23255 R000.0205;23303 R000.0181;22164 R000.0219;22209 R000.0184;22732 R000.0207;22787 R000.0185;22901 R000.0220;22940 R000.0188;23261 R000.0209;23309 R000.0189;23660 R000.0221;23683 R000.0192;23721 R000.0211;23769 R000.0193;23798 R000.0222;23832 R000.0196;23866 R000.0213;23908 R000.0197"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.DegreeTransfer.More.x4_633_2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1157089) 67108864, degreeTerms% "04532 1;04535 -1;16424 -1;16566 -1;17741 -1;17807 -1;17774 -1;17859 -1;21565 -1;21583 -1;22158 -1;22203 -1;22725 -1;22780 -1;22896 -1;22935 -1;23255 -1;23303 -1;22164 -1;22209 -1;22732 -1;22787 -1;22901 -1;22940 -1;23261 -1;23309 -1;23660 -1;23683 -1;23721 -1;23769 -1;23798 -1;23832 -1;23866 -1;23908 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04532 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-987991) 67108864, degreeTerms% "04532 1;04534 -1;21626 -1;21691 -1;22091 -1;22128 -1;22158 -2;22203 -2;22725 -2;22780 -2;22896 -1;22935 -1;23255 -1;23303 -1;23492 -1;23517 -1;23622 -1;23643 -1;23660 -2;23683 -2;23721 -2;23769 -2;23798 -1;23832 -1;23866 -1;23908 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04534 P002.0922;21626 R000.0224;21691 R000.0174;22091 R000.0202;22128 R000.0175;22158 R000.0217;22203 R000.0176;22725 R000.0203;22780 R000.0177;22158 R000.0225;22203 R000.0178;22725 R000.0204;22780 R000.0179;22896 R000.0218;22935 R000.0180;23255 R000.0205;23303 R000.0181;23492 R000.0226;23517 R000.0190;23622 R000.0210;23643 R000.0191;23660 R000.0221;23683 R000.0192;23721 R000.0211;23769 R000.0193;23660 R000.0227;23683 R000.0194;23721 R000.0212;23769 R000.0195;23798 R000.0222;23832 R000.0196;23866 R000.0213;23908 R000.0197"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.DegreeTransfer.More.x4_633_4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04532 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (299279) 33554432, degreeTerms% "04532 1;04533 -1;21635 -1;21700 -1;22096 -1;22133 -1;22164 -2;22209 -2;22732 -2;22787 -2;22901 -1;22940 -1;23261 -1;23309 -1;23492 -1;23517 -1;23622 -1;23643 -1;23660 -2;23683 -2;23721 -2;23769 -2;23798 -1;23832 -1;23866 -1;23908 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04533 P002.0922;21635 R000.0228;21700 R000.0182;22096 R000.0206;22133 R000.0183;22164 R000.0219;22209 R000.0184;22732 R000.0207;22787 R000.0185;22164 R000.0229;22209 R000.0186;22732 R000.0208;22787 R000.0187;22901 R000.0220;22940 R000.0188;23261 R000.0209;23309 R000.0189;23492 R000.0226;23517 R000.0190;23622 R000.0210;23643 R000.0191;23660 R000.0221;23683 R000.0192;23721 R000.0211;23769 R000.0193;23660 R000.0227;23683 R000.0194;23721 R000.0212;23769 R000.0195;23798 R000.0222;23832 R000.0196;23866 R000.0213;23908 R000.0197"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.DegreeTransfer.More.x4_633_5 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00074 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-8362567) 67108864, degreeTerms% "00074 1;00078 -1;00289 -1;00530 -1;00595 -1;00683 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00078 P001.0443;00289 P001.0477;00530 P001.0478;00595 P001.0479;00683 P001.0480"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00074 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-4861317) 67108864, degreeTerms% "00074 1;00084 -1;00279 -1;00530 -1;00579 -1;00683 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00084 P001.0443;00279 P001.0481;00530 P001.0478;00579 P001.0482;00683 P001.0480"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00074 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-3084933) 67108864, degreeTerms% "00074 1;00075 -1;00450 -1;00595 -1;00579 -1;00683 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00075 P001.0443;00450 P001.0483;00579 P001.0482;00595 P001.0479;00683 P001.0480"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00271 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-416809) 33554432, degreeTerms% "00271 1;00272 -1;01974 -1;02425 -1;02557 -1;02790 -1;02722 -1;02926 -1;03091 -1;03337 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00272 P001.0481;01974 P001.0537;02425 P003.0965;02557 P001.0573;02790 P001.0528;02722 P001.0536;02926 P001.0529;03091 P001.0534;03337 P001.0530"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00271 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-91119) 8388608, degreeTerms% "00271 1;00291 -1;00878 -1;02425 -1;01448 -1;02790 -1;01522 -1;02926 -1;02278 -1;03337 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00291 P001.0481;00878 P001.0566;01448 P001.0524;01522 P001.0525;02278 P001.0526;02425 P003.0965;02790 P001.0528;02926 P001.0529;03337 P001.0530"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00271 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-251037) 16777216, degreeTerms% "00271 1;00281 -1;01109 -1;02557 -1;01448 -1;02790 -1;02030 -1;03091 -1;02278 -1;03337 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00281 P001.0481;01109 P001.0572;01448 P001.0524;02030 P001.0532;02278 P001.0526;02557 P001.0573;02790 P001.0528;03091 P001.0534;03337 P001.0530"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00271 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-128291) 33554432, degreeTerms% "00271 1;00275 -1;01164 -1;02722 -1;01522 -1;02926 -1;02030 -1;03091 -1;02278 -1;03337 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00275 P001.0481;01164 P001.0535;01522 P001.0525;02030 P001.0532;02278 P001.0526;02722 P001.0536;02926 P001.0529;03091 P001.0534;03337 P001.0530"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01969 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2682649) 67108864, degreeTerms% "01969 1;01974 -1;04543 -1;06168 -1;06339 -1;08809 -1;06402 -1;08872 -1;09160 -1;12107 -1;12289 -1;12338 -1;12519 -1;12589 -1;12569 -1;12713 -1;13009 -1;13368 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01974 P002.0921;04543 P002.0922;06168 P002.0923;06339 P002.0924;08809 P002.0925;06402 P002.0926;08872 P002.0927;09160 P002.0928;12107 P002.0929;12289 P002.0955;12338 R000.0231;12519 P002.0932;12589 P002.0933;12569 P002.0934;12713 P002.0935;13009 P002.0936;13368 P002.0937"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01969 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (170357) 67108864, degreeTerms% "01969 1;01973 -1;04787 -1;06168 -1;07100 -1;08809 -1;07159 -1;08872 -1;11987 -1;12107 -1;07216 -1;12338 -1;09801 -1;12589 -1;09948 -1;12713 -1;13056 -1;13368 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01973 P002.0921;04787 P002.0938;06168 P002.0923;07100 P002.0939;08809 P002.0925;07159 P002.0940;08872 P002.0927;11987 P002.0941;12107 P002.0929;07216 R000.0232;12338 R000.0231;09801 P002.0943;12589 P002.0933;09948 P002.0944;12713 P002.0935;13056 P002.0945;13368 P002.0937"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01969 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (1678899) 67108864, degreeTerms% "01969 1;01972 -1;05071 -1;06339 -1;07100 -1;08809 -1;08622 -1;09160 -1;11987 -1;12107 -1;09510 -1;12519 -1;09801 -1;12589 -1;12747 -1;13009 -1;13056 -1;13368 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01972 P002.0921;05071 P002.0947;06339 P002.0924;07100 P002.0939;08809 P002.0925;08622 P002.0948;09160 P002.0928;11987 P002.0941;12107 P002.0929;09510 P002.0949;12519 P002.0932;09801 P002.0943;12589 P002.0933;12747 P002.0950;13009 P002.0936;13056 P002.0945;13368 P002.0937"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01969 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (40297) 33554432, degreeTerms% "01969 1;01971 -1;05211 -1;06402 -1;07159 -1;08872 -1;08622 -1;09160 -1;11987 -1;12107 -1;09576 -1;12569 -1;09948 -1;12713 -1;12747 -1;13009 -1;13056 -1;13368 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01971 P002.0921;05211 P002.0956;06402 P002.0926;07159 P002.0940;08872 P002.0927;08622 P002.0948;09160 P002.0928;11987 P002.0941;12107 P002.0929;09576 P002.0952;12569 P002.0934;09948 P002.0944;12713 P002.0935;12747 P002.0950;13009 P002.0936;13056 P002.0945;13368 P002.0937"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01969 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-949903) 67108864, degreeTerms% "01969 1;01970 -1;06026 -1;12289 -1;07216 -1;12338 -1;09510 -1;12519 -1;09801 -1;12589 -1;09576 -1;12569 -1;09948 -1;12713 -1;12747 -1;13009 -1;13056 -1;13368 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01970 P002.0921;06026 P002.0951;12289 P002.0955;07216 R000.0232;12338 R000.0231;09510 P002.0949;12519 P002.0932;09801 P002.0943;12589 P002.0933;09576 P002.0952;12569 P002.0934;09948 P002.0944;12713 P002.0935;12747 P002.0950;13009 P002.0936;13056 P002.0945;13368 P002.0937"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 4 row15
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

end EN.Certificate.ReplayDegreeRows.Rows03408
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03424

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04538 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2553349) 67108864, degreeTerms% "04538 1;04543 -1;16148 -1;16543 -1;16569 -1;17808 -1;16578 -1;17817 -1;17863 -1;21587 -1;21704 -2;22141 -2;22220 -2;22803 -2;22225 -2;22806 -2;22953 -2;23324 -2;23522 -1;23644 -1;23685 -1;23770 -1;23687 -1;23773 -1;23833 -1;23909 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04543 P002.0922;16148 R000.0166;16543 R000.0167;16569 R000.0168;17808 R000.0169;16578 R000.0170;17817 R000.0171;17863 R000.0172;21587 R000.0173;21704 R000.0174;22141 R000.0175;22220 R000.0176;22803 R000.0177;22225 R000.0178;22806 R000.0179;22953 R000.0180;23324 R000.0181;21704 R000.0182;22141 R000.0183;22220 R000.0184;22803 R000.0185;22225 R000.0186;22806 R000.0187;22953 R000.0188;23324 R000.0189;23522 R000.0190;23644 R000.0191;23685 R000.0192;23770 R000.0193;23687 R000.0233;23773 R000.0195;23833 R000.0196;23909 R000.0197"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.DegreeTransfer.More.x4_633_0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04538 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (990217) 67108864, degreeTerms% "04538 1;04542 -1;16408 -1;16543 -1;17742 -1;17808 -1;17745 -1;17817 -1;21566 -1;21587 -1;22104 -2;22141 -2;22748 -2;22803 -2;22751 -2;22806 -2;23276 -2;23324 -2;23623 -1;23644 -1;23722 -1;23770 -1;23725 -1;23773 -1;23867 -1;23909 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04542 P002.0922;16408 R000.0198;16543 R000.0167;17742 R000.0199;17808 R000.0169;17745 R000.0200;17817 R000.0171;21566 R000.0201;21587 R000.0173;22104 R000.0202;22141 R000.0175;22748 R000.0203;22803 R000.0177;22751 R000.0204;22806 R000.0179;23276 R000.0205;23324 R000.0181;22104 R000.0206;22141 R000.0183;22748 R000.0207;22803 R000.0185;22751 R000.0208;22806 R000.0187;23276 R000.0209;23324 R000.0189;23623 R000.0210;23644 R000.0191;23722 R000.0211;23770 R000.0193;23725 R000.0212;23773 R000.0195;23867 R000.0213;23909 R000.0197"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.DegreeTransfer.More.x4_633_1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04538 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1674897) 33554432, degreeTerms% "04538 1;04541 -1;16427 -1;16569 -1;17742 -1;17808 -1;17780 -1;17863 -1;21566 -1;21587 -1;22175 -2;22220 -2;22748 -2;22803 -2;22914 -2;22953 -2;23276 -2;23324 -2;23662 -1;23685 -1;23722 -1;23770 -1;23799 -1;23833 -1;23867 -1;23909 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04541 P002.0922;16427 R000.0215;16569 R000.0168;17742 R000.0199;17808 R000.0169;17780 R000.0216;17863 R000.0172;21566 R000.0201;21587 R000.0173;22175 R000.0217;22220 R000.0176;22748 R000.0203;22803 R000.0177;22914 R000.0218;22953 R000.0180;23276 R000.0205;23324 R000.0181;22175 R000.0219;22220 R000.0184;22748 R000.0207;22803 R000.0185;22914 R000.0220;22953 R000.0188;23276 R000.0209;23324 R000.0189;23662 R000.0221;23685 R000.0192;23722 R000.0211;23770 R000.0193;23799 R000.0222;23833 R000.0196;23867 R000.0213;23909 R000.0197"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.DegreeTransfer.More.x4_633_2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04538 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (40721) 67108864, degreeTerms% "04538 1;04540 -1;16436 -1;16578 -1;17745 -1;17817 -1;17780 -1;17863 -1;21566 -1;21587 -1;22180 -2;22225 -2;22751 -2;22806 -2;22914 -2;22953 -2;23276 -2;23324 -2;23664 -1;23687 -1;23725 -1;23773 -1;23799 -1;23833 -1;23867 -1;23909 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04540 P002.0922;16436 R000.0230;16578 R000.0170;17745 R000.0200;17817 R000.0171;17780 R000.0216;17863 R000.0172;21566 R000.0201;21587 R000.0173;22180 R000.0225;22225 R000.0178;22751 R000.0204;22806 R000.0179;22914 R000.0218;22953 R000.0180;23276 R000.0205;23324 R000.0181;22180 R000.0229;22225 R000.0186;22751 R000.0208;22806 R000.0187;22914 R000.0220;22953 R000.0188;23276 R000.0209;23324 R000.0189;23664 R000.0234;23687 R000.0233;23725 R000.0212;23773 R000.0195;23799 R000.0222;23833 R000.0196;23867 R000.0213;23909 R000.0197"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.DegreeTransfer.More.x4_633_3 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04538 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-3836659) 67108864, degreeTerms% "04538 1;04539 -1;21639 -1;21704 -1;22104 -1;22141 -1;22175 -1;22220 -1;22748 -1;22803 -1;22180 -1;22225 -1;22751 -1;22806 -1;22914 -1;22953 -1;23276 -1;23324 -1;23497 -1;23522 -1;23623 -1;23644 -1;23662 -1;23685 -1;23722 -1;23770 -1;23664 -1;23687 -1;23725 -1;23773 -1;23799 -1;23833 -1;23867 -1;23909 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04539 R000.0223;21639 R000.0224;21704 R000.0174;22104 R000.0202;22141 R000.0175;22175 R000.0217;22220 R000.0176;22748 R000.0203;22803 R000.0177;22180 R000.0225;22225 R000.0178;22751 R000.0204;22806 R000.0179;22914 R000.0218;22953 R000.0180;23276 R000.0205;23324 R000.0181;23497 R000.0226;23522 R000.0190;23623 R000.0210;23644 R000.0191;23662 R000.0221;23685 R000.0192;23722 R000.0211;23770 R000.0193;23664 R000.0234;23687 R000.0233;23725 R000.0212;23773 R000.0195;23799 R000.0222;23833 R000.0196;23867 R000.0213;23909 R000.0197"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.DegreeTransfer.More.x4_633_4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-3836659) 67108864, degreeTerms% "04538 1;04539 -1;21639 -1;21704 -1;22104 -1;22141 -1;22175 -1;22220 -1;22748 -1;22803 -1;22180 -1;22225 -1;22751 -1;22806 -1;22914 -1;22953 -1;23276 -1;23324 -1;23497 -1;23522 -1;23623 -1;23644 -1;23662 -1;23685 -1;23722 -1;23770 -1;23664 -1;23687 -1;23725 -1;23773 -1;23799 -1;23833 -1;23867 -1;23909 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00100 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-11029667) 67108864, degreeTerms% "00100 1;00106 -1;00317 -1;00560 -2;00706 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00106 P001.0443;00317 P001.0481;00560 P001.0478;00560 P001.0482;00706 P001.0480"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00100 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-5548107) 67108864, degreeTerms% "00100 1;00101 -1;00373 -1;00560 -1;00638 -1;00706 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00101 P001.0569;00373 P001.0477;00560 P001.0478;00638 P001.0479;00706 P001.0480"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-5548107) 67108864, degreeTerms% "00100 1;00101 -1;00373 -1;00560 -1;00638 -1;00706 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00306 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-4605677) 67108864, degreeTerms% "00306 1;00307 -1;01990 -1;02454 -1;02591 -2;02845 -2;03112 -1;03358 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00307 P001.0481;01990 P001.0537;02454 P003.0965;02591 P001.0573;02845 P001.0528;02591 P001.0536;02845 P001.0570;03112 P001.0534;03358 P001.0530"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00306 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-497929) 16777216, degreeTerms% "00306 1;00319 -1;00894 -1;02454 -1;01464 -2;02845 -2;02294 -1;03358 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00319 P001.0481;00894 P001.0566;01464 P001.0524;01464 P001.0525;02294 P001.0526;02454 P003.0965;02845 P001.0528;02845 P001.0570;03358 P001.0530"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00306 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (202599) 33554432, degreeTerms% "00306 1;00310 -1;01122 -1;02591 -1;01464 -1;02845 -1;02051 -1;03112 -1;02294 -1;03358 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00310 P001.0571;01122 P001.0572;01464 P001.0524;02051 P001.0532;02294 P001.0526;02591 P001.0573;02845 P001.0528;03112 P001.0534;03358 P001.0530"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (202599) 33554432, degreeTerms% "00306 1;00310 -1;01122 -1;02591 -1;01464 -1;02845 -1;02051 -1;03112 -1;02294 -1;03358 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01986 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1265845) 33554432, degreeTerms% "01986 1;01990 -1;04548 -1;06174 -1;06360 -2;08823 -2;09172 -1;12113 -1;12301 -1;12351 -1;12531 -2;12610 -2;13015 -1;13374 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01990 P002.0921;04548 P002.0922;06174 P002.0923;06360 P002.0924;08823 P002.0925;06360 P002.0926;08823 P002.0927;09172 P002.0928;12113 P002.0929;12301 P002.0955;12351 R000.0231;12531 P002.0932;12610 P002.0933;12531 P002.0934;12610 P002.0935;13015 P002.0936;13374 P002.0937"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01986 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-154311) 67108864, degreeTerms% "01986 1;01989 -1;04793 -1;06174 -1;07113 -2;08823 -2;11993 -1;12113 -1;07222 -1;12351 -1;09822 -2;12610 -2;13063 -1;13374 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01989 P002.0921;04793 P002.0938;06174 P002.0923;07113 P002.0939;08823 P002.0925;07113 P002.0940;08823 P002.0927;11993 P002.0941;12113 P002.0929;07222 R000.0232;12351 R000.0231;09822 P002.0943;12610 P002.0933;09822 P002.0944;12610 P002.0935;13063 P002.0945;13374 P002.0937"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01986 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (184759) 33554432, degreeTerms% "01986 1;01988 -1;05106 -1;06360 -1;07113 -1;08823 -1;08635 -1;09172 -1;11993 -1;12113 -1;09522 -1;12531 -1;09822 -1;12610 -1;12754 -1;13015 -1;13063 -1;13374 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01988 P002.0946;05106 P002.0947;06360 P002.0924;07113 P002.0939;08823 P002.0925;08635 P002.0948;09172 P002.0928;11993 P002.0941;12113 P002.0929;09522 P002.0949;12531 P002.0932;09822 P002.0943;12610 P002.0933;12754 P002.0950;13015 P002.0936;13063 P002.0945;13374 P002.0937"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows03424
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03440

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01986 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (184759) 33554432, degreeTerms% "01986 1;01988 -1;05106 -1;06360 -1;07113 -1;08823 -1;08635 -1;09172 -1;11993 -1;12113 -1;09522 -1;12531 -1;09822 -1;12610 -1;12754 -1;13015 -1;13063 -1;13374 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01988 P002.0946;05106 P002.0947;06360 P002.0924;07113 P002.0939;08823 P002.0925;08635 P002.0948;09172 P002.0928;11993 P002.0941;12113 P002.0929;09522 P002.0949;12531 P002.0932;09822 P002.0943;12610 P002.0933;12754 P002.0950;13015 P002.0936;13063 P002.0945;13374 P002.0937"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01986 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-176701) 4194304, degreeTerms% "01986 1;01987 -1;06033 -1;12301 -1;07222 -1;12351 -1;09522 -2;12531 -2;09822 -2;12610 -2;12754 -1;13015 -1;13063 -1;13374 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01987 P002.0921;06033 P002.0951;12301 P002.0955;07222 R000.0232;12351 R000.0231;09522 P002.0949;12531 P002.0932;09822 P002.0943;12610 P002.0933;09522 P002.0952;12531 P002.0934;09822 P002.0944;12610 P002.0935;12754 P002.0950;13015 P002.0936;13063 P002.0945;13374 P002.0937"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04544 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2952921) 33554432, degreeTerms% "04544 1;04548 -1;16149 -1;16544 -1;16572 -2;17810 -2;17865 -1;21588 -1;21705 -2;22142 -2;22222 -4;22804 -4;22954 -2;23325 -2;23523 -1;23645 -1;23686 -2;23771 -2;23834 -1;23910 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04548 P002.0922;16149 R000.0166;16544 R000.0167;16572 R000.0168;17810 R000.0169;16572 R000.0170;17810 R000.0171;17865 R000.0172;21588 R000.0173;21705 R000.0174;22142 R000.0175;22222 R000.0176;22804 R000.0177;22222 R000.0178;22804 R000.0179;22954 R000.0180;23325 R000.0181;21705 R000.0182;22142 R000.0183;22222 R000.0184;22804 R000.0185;22222 R000.0186;22804 R000.0187;22954 R000.0188;23325 R000.0189;23523 R000.0190;23645 R000.0191;23686 R000.0235;23771 R000.0193;23686 R000.0233;23771 R000.0195;23834 R000.0196;23910 R000.0197"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.DegreeTransfer.More.x4_633_0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04544 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-963089) 67108864, degreeTerms% "04544 1;04547 -1;16409 -1;16544 -1;17743 -2;17810 -2;21567 -1;21588 -1;22105 -2;22142 -2;22749 -4;22804 -4;23277 -2;23325 -2;23624 -1;23645 -1;23723 -2;23771 -2;23868 -1;23910 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04547 P002.0922;16409 R000.0198;16544 R000.0167;17743 R000.0199;17810 R000.0169;17743 R000.0200;17810 R000.0171;21567 R000.0201;21588 R000.0173;22105 R000.0202;22142 R000.0175;22749 R000.0203;22804 R000.0177;22749 R000.0204;22804 R000.0179;23277 R000.0205;23325 R000.0181;22105 R000.0206;22142 R000.0183;22749 R000.0207;22804 R000.0185;22749 R000.0208;22804 R000.0187;23277 R000.0209;23325 R000.0189;23624 R000.0210;23645 R000.0191;23723 R000.0211;23771 R000.0193;23723 R000.0212;23771 R000.0195;23868 R000.0213;23910 R000.0197"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.DegreeTransfer.More.x4_633_1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04544 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1716147) 67108864, degreeTerms% "04544 1;04546 -1;16430 -1;16572 -1;17743 -1;17810 -1;17782 -1;17865 -1;21567 -1;21588 -1;22177 -2;22222 -2;22749 -2;22804 -2;22915 -2;22954 -2;23277 -2;23325 -2;23663 -1;23686 -1;23723 -1;23771 -1;23800 -1;23834 -1;23868 -1;23910 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04546 R000.0214;16430 R000.0215;16572 R000.0168;17743 R000.0199;17810 R000.0169;17782 R000.0216;17865 R000.0172;21567 R000.0201;21588 R000.0173;22177 R000.0217;22222 R000.0176;22749 R000.0203;22804 R000.0177;22915 R000.0218;22954 R000.0180;23277 R000.0205;23325 R000.0181;22177 R000.0219;22222 R000.0184;22749 R000.0207;22804 R000.0185;22915 R000.0220;22954 R000.0188;23277 R000.0209;23325 R000.0189;23663 R000.0236;23686 R000.0235;23723 R000.0211;23771 R000.0193;23800 R000.0222;23834 R000.0196;23868 R000.0213;23910 R000.0197"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.DegreeTransfer.More.x4_633_2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1716147) 67108864, degreeTerms% "04544 1;04546 -1;16430 -1;16572 -1;17743 -1;17810 -1;17782 -1;17865 -1;21567 -1;21588 -1;22177 -2;22222 -2;22749 -2;22804 -2;22915 -2;22954 -2;23277 -2;23325 -2;23663 -1;23686 -1;23723 -1;23771 -1;23800 -1;23834 -1;23868 -1;23910 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04544 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-7142747) 67108864, degreeTerms% "04544 1;04545 -1;21640 -1;21705 -1;22105 -1;22142 -1;22177 -2;22222 -2;22749 -2;22804 -2;22915 -1;22954 -1;23277 -1;23325 -1;23498 -1;23523 -1;23624 -1;23645 -1;23663 -2;23686 -2;23723 -2;23771 -2;23800 -1;23834 -1;23868 -1;23910 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04545 R000.0223;21640 R000.0224;21705 R000.0174;22105 R000.0202;22142 R000.0175;22177 R000.0217;22222 R000.0176;22749 R000.0203;22804 R000.0177;22177 R000.0225;22222 R000.0178;22749 R000.0204;22804 R000.0179;22915 R000.0218;22954 R000.0180;23277 R000.0205;23325 R000.0181;23498 R000.0226;23523 R000.0190;23624 R000.0210;23645 R000.0191;23663 R000.0236;23686 R000.0235;23723 R000.0211;23771 R000.0193;23663 R000.0234;23686 R000.0233;23723 R000.0212;23771 R000.0195;23800 R000.0222;23834 R000.0196;23868 R000.0213;23910 R000.0197"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.DegreeTransfer.More.x4_633_4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-7142747) 67108864, degreeTerms% "04544 1;04545 -1;21640 -1;21705 -1;22105 -1;22142 -1;22177 -2;22222 -2;22749 -2;22804 -2;22915 -1;22954 -1;23277 -1;23325 -1;23498 -1;23523 -1;23624 -1;23645 -1;23663 -2;23686 -2;23723 -2;23771 -2;23800 -1;23834 -1;23868 -1;23910 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00092 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2726735) 33554432, degreeTerms% "00092 1;00093 -1;00383 -1;00550 -1;00644 -1;00697 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00093 P001.0443;00383 P001.0483;00550 P001.0482;00644 P001.0479;00697 P001.0480"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00092 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-11259031) 67108864, degreeTerms% "00092 1;00101 -1;00308 -1;00550 -1;00544 -1;00697 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00101 P001.0443;00308 P001.0481;00544 P001.0478;00550 P001.0482;00697 P001.0480"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00092 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-4269325) 67108864, degreeTerms% "00092 1;00096 -1;00367 -1;00644 -1;00544 -1;00697 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00096 P001.0443;00367 P001.0477;00544 P001.0478;00644 P001.0479;00697 P001.0480"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00365 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-629851) 33554432, degreeTerms% "00365 1;00366 -1;02011 -1;02466 -1;02595 -1;02887 -1;02743 -1;03002 -1;03199 -1;03445 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00366 P001.0481;02011 P001.0537;02466 P003.0965;02595 P001.0533;02887 P001.0528;02743 P001.0536;03002 P001.0529;03199 P001.0534;03445 P001.0530"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00365 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1848869) 67108864, degreeTerms% "00365 1;00385 -1;00927 -1;02466 -1;01501 -1;02887 -1;01580 -1;03002 -1;02326 -1;03445 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00385 P001.0481;00927 P001.0566;01501 P001.0524;01580 P001.0525;02326 P001.0526;02466 P003.0965;02887 P001.0528;03002 P001.0529;03445 P001.0530"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00365 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (277245) 33554432, degreeTerms% "00365 1;00375 -1;01125 -1;02595 -1;01501 -1;02887 -1;02088 -1;03199 -1;02326 -1;03445 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00375 P001.0481;01125 P001.0531;01501 P001.0524;02088 P001.0532;02326 P001.0526;02595 P001.0533;02887 P001.0528;03199 P001.0534;03445 P001.0530"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00365 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (627785) 67108864, degreeTerms% "00365 1;00369 -1;01206 -1;02743 -1;01580 -1;03002 -1;02088 -1;03199 -1;02326 -1;03445 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00369 P001.0481;01206 P001.0535;01580 P001.0525;02088 P001.0532;02326 P001.0526;02743 P001.0536;03002 P001.0529;03199 P001.0534;03445 P001.0530"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02006 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2728937) 67108864, degreeTerms% "02006 1;02011 -1;04554 -1;06188 -1;06346 -1;08837 -1;06381 -1;08886 -1;09153 -1;12131 -1;12306 -1;12356 -1;12532 -1;12624 -1;12576 -1;12720 -1;13022 -1;13381 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02011 P002.0921;04554 P002.0922;06188 P002.0923;06346 P002.0924;08837 P002.0925;06381 P002.0926;08886 P002.0927;09153 P002.0928;12131 P002.0929;12306 P002.0955;12356 R000.0231;12532 P003.0963;12624 P002.0933;12576 P002.0934;12720 P002.0935;13022 P002.0936;13381 P002.0937"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows03440
end
end
end
