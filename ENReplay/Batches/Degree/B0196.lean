module

meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayDegreeMaskMoves.Rows12480
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791
public import ENReplay.Keys.P020
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P037
public import ENReplay.Keys.P043
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P049
public import ENReplay.Keys.P050
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055
public import ENReplay.Keys.P056
public import ENReplay.Keys.P059
public import ENReplay.Keys.P060
public import ENReplay.Keys.P061
public import ENReplay.Keys.P064
public import ENReplay.Keys.P065
public import ENReplay.Keys.P067
public import ENReplay.Keys.P068
public import ENReplay.Keys.P069

@[expose] public section

/- ENReplay.Batches.Degree.B0196 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows12544

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10467 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-262891) 67108864, degreeTerms% "10467 1;10468 -1;28150 -1;28792 -1;32714 -1;32964 -1;29379 -1;30075 -1;33939 -1;34203 -1;37110 -1;37401 -1;39273 -1;39612 -1;37609 -1;37704 -1;40011 -1;40208 -1;39140 -1;41000 -1;41148 -1;41275 -1;41192 -1;41362 -1;41930 -1;41987 -1;42100 -1;42156 -1;42346 -1;42411 -1;42464 -1;42521 -1;42628 -1;42748 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10468 B12480.69;28150 B12480.132;28792 B12480.86;32714 B12480.110;32964 B12480.87;29379 B12480.122;30075 B12480.88;33939 B12480.111;34203 B12480.89;37110 B12480.128;37401 B12480.90;39273 B12480.112;39612 B12480.91;37609 B12480.123;37704 B12480.92;40011 B12480.113;40208 B12480.93;39140 B12480.131;41000 B12480.94;41148 B12480.114;41275 B12480.95;41192 B12480.124;41362 B12480.96;41930 B12480.115;41987 B12480.97;42100 B12480.129;42156 B12480.98;42346 B12480.116;42411 B12480.99;42464 B12480.125;42521 B12480.100;42628 B12480.117;42748 B12480.101"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10474 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (363655) 33554432, degreeTerms% "10474 1;10480 -1;18746 -1;20511 -1;20559 -1;21309 -1;27336 -1;29425 -1;29503 -1;31939 -1;28609 -1;30051 -1;32921 -1;34140 -1;37328 -1;37665 -1;39539 -1;40122 -1;28796 -1;32979 -1;30100 -1;34231 -1;37394 -1;39630 -1;37709 -1;40214 -1;41034 -1;41300 -1;41374 -1;41989 -1;42157 -1;42412 -1;42524 -1;42749 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10480 B12480.69;18746 B12480.70;20511 B12480.71;20559 B12480.72;21309 B12480.73;27336 B12480.139;29425 B12480.75;29503 B12480.76;31939 B12480.77;28609 B12480.78;30051 B12480.79;32921 B12480.80;34140 B12480.81;37328 B12480.82;37665 B12480.83;39539 B12480.84;40122 B12480.85;28796 B12480.86;32979 B12480.87;30100 B12480.88;34231 B12480.89;37394 B12480.140;39630 B12480.91;37709 B12480.92;40214 B12480.93;41034 B12480.94;41300 B12480.95;41374 B12480.141;41989 B12480.142;42157 B12480.98;42412 B12480.99;42524 B12480.100;42749 B12480.101"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10474 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (8375) 33554432, degreeTerms% "10474 1;10479 -1;19183 -1;20511 -1;21155 -1;21309 -1;27913 -1;29425 -1;31781 -1;31939 -1;28016 -1;30051 -1;33497 -1;34140 -1;35807 -1;37665 -1;39953 -1;40122 -1;32729 -1;32979 -1;33954 -1;34231 -1;39279 -1;39630 -1;40017 -1;40214 -1;41156 -1;41300 -1;41939 -1;41989 -1;42347 -1;42412 -1;42629 -1;42749 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10479 B12480.69;19183 B12480.102;20511 B12480.71;21155 B12480.103;21309 B12480.73;27913 B12480.104;29425 B12480.75;31781 B12480.105;31939 B12480.77;28016 B12480.106;30051 B12480.79;33497 B12480.107;34140 B12480.81;35807 B12480.108;37665 B12480.83;39953 B12480.109;40122 B12480.85;32729 B12480.110;32979 B12480.87;33954 B12480.111;34231 B12480.89;39279 B12480.112;39630 B12480.91;40017 B12480.113;40214 B12480.93;41156 B12480.133;41300 B12480.95;41939 B12480.134;41989 B12480.142;42347 B12480.116;42412 B12480.99;42629 B12480.117;42749 B12480.101"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10474 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (109687) 67108864, degreeTerms% "10474 1;10478 -1;19645 -1;20559 -1;21155 -1;21309 -1;29014 -1;29503 -1;31781 -1;31939 -1;32663 -1;32921 -1;33497 -1;34140 -1;39201 -1;39539 -1;39953 -1;40122 -1;29398 -1;30100 -1;33954 -1;34231 -1;37614 -1;37709 -1;40017 -1;40214 -1;41219 -1;41374 -1;41939 -1;41989 -1;42467 -1;42524 -1;42629 -1;42749 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10478 B12480.69;19645 B12480.118;20559 B12480.72;21155 B12480.103;21309 B12480.73;29014 B12480.119;29503 B12480.76;31781 B12480.105;31939 B12480.77;32663 B12480.120;32921 B12480.80;33497 B12480.107;34140 B12480.81;39201 B12480.121;39539 B12480.84;39953 B12480.109;40122 B12480.85;29398 B12480.122;30100 B12480.88;33954 B12480.111;34231 B12480.89;37614 B12480.123;37709 B12480.92;40017 B12480.113;40214 B12480.93;41219 B12480.124;41374 B12480.141;41939 B12480.134;41989 B12480.142;42467 B12480.125;42524 B12480.100;42629 B12480.117;42749 B12480.101"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10474 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-198739) 33554432, degreeTerms% "10474 1;10477 -1;25783 -1;27336 -1;27913 -1;29425 -1;29014 -1;29503 -1;31781 -1;31939 -1;33172 -1;37328 -1;35807 -1;37665 -1;39201 -1;39539 -1;39953 -1;40122 -1;37091 -1;37394 -1;39279 -1;39630 -1;37614 -1;37709 -1;40017 -1;40214 -1;42101 -1;42157 -1;42347 -1;42412 -1;42467 -1;42524 -1;42629 -1;42749 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10477 B12480.69;25783 B12480.126;27336 B12480.139;27913 B12480.104;29425 B12480.75;29014 B12480.119;29503 B12480.76;31781 B12480.105;31939 B12480.77;33172 B12480.127;37328 B12480.82;35807 B12480.108;37665 B12480.83;39201 B12480.121;39539 B12480.84;39953 B12480.109;40122 B12480.85;37091 B12480.128;37394 B12480.140;39279 B12480.112;39630 B12480.91;37614 B12480.123;37709 B12480.92;40017 B12480.113;40214 B12480.93;42101 B12480.137;42157 B12480.98;42347 B12480.116;42412 B12480.99;42467 B12480.125;42524 B12480.100;42629 B12480.117;42749 B12480.101"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10474 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-114577) 67108864, degreeTerms% "10474 1;10476 -1;26646 -1;28609 -1;28016 -1;30051 -1;32663 -1;32921 -1;33497 -1;34140 -1;33172 -1;37328 -1;35807 -1;37665 -1;39201 -1;39539 -1;39953 -1;40122 -1;39186 -1;41034 -1;41156 -1;41300 -1;41219 -1;41374 -1;41939 -1;41989 -1;42101 -1;42157 -1;42347 -1;42412 -1;42467 -1;42524 -1;42629 -1;42749 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10476 B12480.69;26646 B12480.130;28609 B12480.78;28016 B12480.106;30051 B12480.79;32663 B12480.120;32921 B12480.80;33497 B12480.107;34140 B12480.81;33172 B12480.127;37328 B12480.82;35807 B12480.108;37665 B12480.83;39201 B12480.121;39539 B12480.84;39953 B12480.109;40122 B12480.85;39186 B12480.131;41034 B12480.94;41156 B12480.133;41300 B12480.95;41219 B12480.124;41374 B12480.141;41939 B12480.134;41989 B12480.142;42101 B12480.137;42157 B12480.98;42347 B12480.116;42412 B12480.99;42467 B12480.125;42524 B12480.100;42629 B12480.117;42749 B12480.101"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10474 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-15363) 1048576, degreeTerms% "10474 1;10475 -1;28154 -1;28796 -1;32729 -1;32979 -1;29398 -1;30100 -1;33954 -1;34231 -1;37091 -1;37394 -1;39279 -1;39630 -1;37614 -1;37709 -1;40017 -1;40214 -1;39186 -1;41034 -1;41156 -1;41300 -1;41219 -1;41374 -1;41939 -1;41989 -1;42101 -1;42157 -1;42347 -1;42412 -1;42467 -1;42524 -1;42629 -1;42749 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10475 B12480.69;28154 B12480.132;28796 B12480.86;32729 B12480.110;32979 B12480.87;29398 B12480.122;30100 B12480.88;33954 B12480.111;34231 B12480.89;37091 B12480.128;37394 B12480.140;39279 B12480.112;39630 B12480.91;37614 B12480.123;37709 B12480.92;40017 B12480.113;40214 B12480.93;39186 B12480.131;41034 B12480.94;41156 B12480.133;41300 B12480.95;41219 B12480.124;41374 B12480.141;41939 B12480.134;41989 B12480.142;42101 B12480.137;42157 B12480.98;42347 B12480.116;42412 B12480.99;42467 B12480.125;42524 B12480.100;42629 B12480.117;42749 B12480.101"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10481 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-467333) 16777216, degreeTerms% "10481 1;10487 -1;18747 -1;20512 -1;20561 -1;21311 -1;27338 -1;29427 -1;29506 -1;31941 -1;28600 -1;30033 -1;32912 -1;34130 -1;37329 -1;37666 -1;39540 -1;40123 -1;28798 -1;32980 -1;30101 -1;34232 -1;37398 -1;39632 -1;37711 -1;40216 -1;41017 -1;41290 -1;41375 -1;41990 -1;42158 -1;42413 -1;42526 -1;42750 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10487 B12480.69;18747 B12480.70;20512 B12480.71;20561 B12480.72;21311 B12480.73;27338 B12480.139;29427 B12480.75;29506 B12480.76;31941 B12480.77;28600 B12480.78;30033 B12480.79;32912 B12480.80;34130 B12480.81;37329 B12480.82;37666 B12480.83;39540 B12480.84;40123 B12480.85;28798 B12480.86;32980 B12480.87;30101 B12480.88;34232 B12480.89;37398 B12480.140;39632 B12480.91;37711 B12480.92;40216 B12480.93;41017 B12480.94;41290 B12480.95;41375 B12480.96;41990 B12480.97;42158 B12480.98;42413 B12480.99;42526 B12480.100;42750 B12480.101"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10481 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-3212087) 67108864, degreeTerms% "10481 1;10486 -1;19184 -1;20512 -1;21156 -1;21311 -1;27914 -1;29427 -1;31782 -1;31941 -1;28011 -1;30033 -1;33491 -1;34130 -1;35809 -1;37666 -1;39954 -1;40123 -1;32730 -1;32980 -1;33955 -1;34232 -1;39281 -1;39632 -1;40019 -1;40216 -1;41151 -1;41290 -1;41933 -1;41990 -1;42348 -1;42413 -1;42630 -1;42750 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10486 B12480.69;19184 B12480.102;20512 B12480.71;21156 B12480.103;21311 B12480.73;27914 B12480.104;29427 B12480.75;31782 B12480.105;31941 B12480.77;28011 B12480.106;30033 B12480.79;33491 B12480.107;34130 B12480.81;35809 B12480.108;37666 B12480.83;39954 B12480.109;40123 B12480.85;32730 B12480.110;32980 B12480.87;33955 B12480.111;34232 B12480.89;39281 B12480.112;39632 B12480.91;40019 B12480.113;40216 B12480.93;41151 B12480.133;41290 B12480.95;41933 B12480.134;41990 B12480.97;42348 B12480.116;42413 B12480.99;42630 B12480.117;42750 B12480.101"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10481 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-8461) 262144, degreeTerms% "10481 1;10485 -1;19647 -1;20561 -1;21156 -1;21311 -1;29016 -1;29506 -1;31782 -1;31941 -1;32654 -1;32912 -1;33491 -1;34130 -1;39202 -1;39540 -1;39954 -1;40123 -1;29399 -1;30101 -1;33955 -1;34232 -1;37616 -1;37711 -1;40019 -1;40216 -1;41210 -1;41375 -1;41933 -1;41990 -1;42469 -1;42526 -1;42630 -1;42750 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10485 B12480.69;19647 B12480.118;20561 B12480.72;21156 B12480.103;21311 B12480.73;29016 B12480.119;29506 B12480.76;31782 B12480.105;31941 B12480.77;32654 B12480.120;32912 B12480.80;33491 B12480.107;34130 B12480.81;39202 B12480.121;39540 B12480.84;39954 B12480.109;40123 B12480.85;29399 B12480.122;30101 B12480.88;33955 B12480.111;34232 B12480.89;37616 B12480.123;37711 B12480.92;40019 B12480.113;40216 B12480.93;41210 B12480.124;41375 B12480.96;41933 B12480.134;41990 B12480.97;42469 B12480.125;42526 B12480.100;42630 B12480.117;42750 B12480.101"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10481 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-297217) 16777216, degreeTerms% "10481 1;10484 -1;25788 -1;27338 -1;27914 -1;29427 -1;29016 -1;29506 -1;31782 -1;31941 -1;33175 -1;37329 -1;35809 -1;37666 -1;39202 -1;39540 -1;39954 -1;40123 -1;37094 -1;37398 -1;39281 -1;39632 -1;37616 -1;37711 -1;40019 -1;40216 -1;42102 -1;42158 -1;42348 -1;42413 -1;42469 -1;42526 -1;42630 -1;42750 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10484 B12480.69;25788 B12480.126;27338 B12480.139;27914 B12480.104;29427 B12480.75;29016 B12480.119;29506 B12480.76;31782 B12480.105;31941 B12480.77;33175 B12480.127;37329 B12480.82;35809 B12480.108;37666 B12480.83;39202 B12480.121;39540 B12480.84;39954 B12480.109;40123 B12480.85;37094 B12480.128;37398 B12480.140;39281 B12480.112;39632 B12480.91;37616 B12480.123;37711 B12480.92;40019 B12480.113;40216 B12480.93;42102 B12480.129;42158 B12480.98;42348 B12480.116;42413 B12480.99;42469 B12480.125;42526 B12480.100;42630 B12480.117;42750 B12480.101"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10481 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1241209) 67108864, degreeTerms% "10481 1;10483 -1;26604 -1;28600 -1;28011 -1;30033 -1;32654 -1;32912 -1;33491 -1;34130 -1;33175 -1;37329 -1;35809 -1;37666 -1;39202 -1;39540 -1;39954 -1;40123 -1;39132 -1;41017 -1;41151 -1;41290 -1;41210 -1;41375 -1;41933 -1;41990 -1;42102 -1;42158 -1;42348 -1;42413 -1;42469 -1;42526 -1;42630 -1;42750 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10483 B12480.69;26604 B12480.130;28600 B12480.78;28011 B12480.106;30033 B12480.79;32654 B12480.120;32912 B12480.80;33491 B12480.107;34130 B12480.81;33175 B12480.127;37329 B12480.82;35809 B12480.108;37666 B12480.83;39202 B12480.121;39540 B12480.84;39954 B12480.109;40123 B12480.85;39132 B12480.131;41017 B12480.94;41151 B12480.133;41290 B12480.95;41210 B12480.124;41375 B12480.96;41933 B12480.134;41990 B12480.97;42102 B12480.129;42158 B12480.98;42348 B12480.116;42413 B12480.99;42469 B12480.125;42526 B12480.100;42630 B12480.117;42750 B12480.101"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10481 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1296485) 33554432, degreeTerms% "10481 1;10482 -1;28155 -1;28798 -1;32730 -1;32980 -1;29399 -1;30101 -1;33955 -1;34232 -1;37094 -1;37398 -1;39281 -1;39632 -1;37616 -1;37711 -1;40019 -1;40216 -1;39132 -1;41017 -1;41151 -1;41290 -1;41210 -1;41375 -1;41933 -1;41990 -1;42102 -1;42158 -1;42348 -1;42413 -1;42469 -1;42526 -1;42630 -1;42750 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10482 B12480.69;28155 B12480.132;28798 B12480.86;32730 B12480.110;32980 B12480.87;29399 B12480.122;30101 B12480.88;33955 B12480.111;34232 B12480.89;37094 B12480.128;37398 B12480.140;39281 B12480.112;39632 B12480.91;37616 B12480.123;37711 B12480.92;40019 B12480.113;40216 B12480.93;39132 B12480.131;41017 B12480.94;41151 B12480.133;41290 B12480.95;41210 B12480.124;41375 B12480.96;41933 B12480.134;41990 B12480.97;42102 B12480.129;42158 B12480.98;42348 B12480.116;42413 B12480.99;42469 B12480.125;42526 B12480.100;42630 B12480.117;42750 B12480.101"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10488 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-3607) 1048576, degreeTerms% "10488 1;10494 -1;18748 -1;20513 -1;20560 -1;21312 -1;27339 -1;29428 -1;29505 -1;31942 -1;28611 -1;30052 -1;32922 -1;34141 -1;37331 -1;37667 -1;39541 -1;40124 -1;28777 -1;32970 -1;30081 -1;34221 -1;37395 -1;39631 -1;37710 -1;40215 -1;41026 -1;41301 -1;41369 -1;41991 -1;42159 -1;42414 -1;42525 -1;42751 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10494 B12480.69;18748 B12480.70;20513 B12480.71;20560 B12480.72;21312 B12480.73;27339 B12480.139;29428 B12480.75;29505 B12480.76;31942 B12480.77;28611 B12480.78;30052 B12480.79;32922 B12480.80;34141 B12480.81;37331 B12480.82;37667 B12480.83;39541 B12480.84;40124 B12480.85;28777 B12480.86;32970 B12480.87;30081 B12480.88;34221 B12480.89;37395 B12480.140;39631 B12480.91;37710 B12480.92;40215 B12480.93;41026 B12480.94;41301 B12480.95;41369 B12480.141;41991 B12480.142;42159 B12480.98;42414 B12480.99;42525 B12480.100;42751 B12480.101"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10488 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-521049) 33554432, degreeTerms% "10488 1;10493 -1;19185 -1;20513 -1;21157 -1;21312 -1;27915 -1;29428 -1;31783 -1;31942 -1;28017 -1;30052 -1;33498 -1;34141 -1;35811 -1;37667 -1;39955 -1;40124 -1;32720 -1;32970 -1;33945 -1;34221 -1;39280 -1;39631 -1;40018 -1;40215 -1;41157 -1;41301 -1;41940 -1;41991 -1;42349 -1;42414 -1;42631 -1;42751 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10493 B12480.69;19185 B12480.102;20513 B12480.71;21157 B12480.103;21312 B12480.73;27915 B12480.104;29428 B12480.75;31783 B12480.105;31942 B12480.77;28017 B12480.106;30052 B12480.79;33498 B12480.107;34141 B12480.81;35811 B12480.108;37667 B12480.83;39955 B12480.109;40124 B12480.85;32720 B12480.110;32970 B12480.87;33945 B12480.111;34221 B12480.89;39280 B12480.112;39631 B12480.91;40018 B12480.113;40215 B12480.93;41157 B12480.114;41301 B12480.95;41940 B12480.115;41991 B12480.142;42349 B12480.116;42414 B12480.99;42631 B12480.117;42751 B12480.101"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10488 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1943585) 67108864, degreeTerms% "10488 1;10492 -1;19646 -1;20560 -1;21157 -1;21312 -1;29015 -1;29505 -1;31783 -1;31942 -1;32664 -1;32922 -1;33498 -1;34141 -1;39203 -1;39541 -1;39955 -1;40124 -1;29387 -1;30081 -1;33945 -1;34221 -1;37615 -1;37710 -1;40018 -1;40215 -1;41200 -1;41369 -1;41940 -1;41991 -1;42468 -1;42525 -1;42631 -1;42751 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10492 B12480.69;19646 B12480.118;20560 B12480.72;21157 B12480.103;21312 B12480.73;29015 B12480.119;29505 B12480.76;31783 B12480.105;31942 B12480.77;32664 B12480.120;32922 B12480.80;33498 B12480.107;34141 B12480.81;39203 B12480.121;39541 B12480.84;39955 B12480.109;40124 B12480.85;29387 B12480.122;30081 B12480.88;33945 B12480.111;34221 B12480.89;37615 B12480.123;37710 B12480.92;40018 B12480.113;40215 B12480.93;41200 B12480.124;41369 B12480.141;41940 B12480.115;41991 B12480.142;42468 B12480.125;42525 B12480.100;42631 B12480.117;42751 B12480.101"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12544
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12560

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10488 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2597087) 67108864, degreeTerms% "10488 1;10491 -1;25789 -1;27339 -1;27915 -1;29428 -1;29015 -1;29505 -1;31783 -1;31942 -1;33181 -1;37331 -1;35811 -1;37667 -1;39203 -1;39541 -1;39955 -1;40124 -1;37092 -1;37395 -1;39280 -1;39631 -1;37615 -1;37710 -1;40018 -1;40215 -1;42103 -1;42159 -1;42349 -1;42414 -1;42468 -1;42525 -1;42631 -1;42751 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10491 B12480.69;25789 B12480.126;27339 B12480.139;27915 B12480.104;29428 B12480.75;29015 B12480.119;29505 B12480.76;31783 B12480.105;31942 B12480.77;33181 B12480.127;37331 B12480.82;35811 B12480.108;37667 B12480.83;39203 B12480.121;39541 B12480.84;39955 B12480.109;40124 B12480.85;37092 B12480.128;37395 B12480.140;39280 B12480.112;39631 B12480.91;37615 B12480.123;37710 B12480.92;40018 B12480.113;40215 B12480.93;42103 B12480.129;42159 B12480.98;42349 B12480.116;42414 B12480.99;42468 B12480.125;42525 B12480.100;42631 B12480.117;42751 B12480.101"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10488 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-757661) 33554432, degreeTerms% "10488 1;10490 -1;26647 -1;28611 -1;28017 -1;30052 -1;32664 -1;32922 -1;33498 -1;34141 -1;33181 -1;37331 -1;35811 -1;37667 -1;39203 -1;39541 -1;39955 -1;40124 -1;39166 -1;41026 -1;41157 -1;41301 -1;41200 -1;41369 -1;41940 -1;41991 -1;42103 -1;42159 -1;42349 -1;42414 -1;42468 -1;42525 -1;42631 -1;42751 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10490 B12480.69;26647 B12480.130;28611 B12480.78;28017 B12480.106;30052 B12480.79;32664 B12480.120;32922 B12480.80;33498 B12480.107;34141 B12480.81;33181 B12480.127;37331 B12480.82;35811 B12480.108;37667 B12480.83;39203 B12480.121;39541 B12480.84;39955 B12480.109;40124 B12480.85;39166 B12480.131;41026 B12480.94;41157 B12480.114;41301 B12480.95;41200 B12480.124;41369 B12480.141;41940 B12480.115;41991 B12480.142;42103 B12480.129;42159 B12480.98;42349 B12480.116;42414 B12480.99;42468 B12480.125;42525 B12480.100;42631 B12480.117;42751 B12480.101"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10488 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1077591) 16777216, degreeTerms% "10488 1;10489 -1;28137 -1;28777 -1;32720 -1;32970 -1;29387 -1;30081 -1;33945 -1;34221 -1;37092 -1;37395 -1;39280 -1;39631 -1;37615 -1;37710 -1;40018 -1;40215 -1;39166 -1;41026 -1;41157 -1;41301 -1;41200 -1;41369 -1;41940 -1;41991 -1;42103 -1;42159 -1;42349 -1;42414 -1;42468 -1;42525 -1;42631 -1;42751 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10489 B12480.69;28137 B12480.132;28777 B12480.86;32720 B12480.110;32970 B12480.87;29387 B12480.122;30081 B12480.88;33945 B12480.111;34221 B12480.89;37092 B12480.128;37395 B12480.140;39280 B12480.112;39631 B12480.91;37615 B12480.123;37710 B12480.92;40018 B12480.113;40215 B12480.93;39166 B12480.131;41026 B12480.94;41157 B12480.114;41301 B12480.95;41200 B12480.124;41369 B12480.141;41940 B12480.115;41991 B12480.142;42103 B12480.129;42159 B12480.98;42349 B12480.116;42414 B12480.99;42468 B12480.125;42525 B12480.100;42631 B12480.117;42751 B12480.101"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10495 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2635707) 67108864, degreeTerms% "10495 1;10501 -1;18750 -1;20514 -1;20562 -1;21313 -1;27344 -1;29429 -1;29507 -1;31943 -1;28612 -1;30036 -1;32923 -1;34142 -1;37333 -1;37669 -1;39542 -1;40126 -1;28799 -1;32981 -1;30102 -1;34233 -1;37400 -1;39633 -1;37712 -1;40217 -1;41035 -1;41303 -1;41377 -1;41996 -1;42163 -1;42418 -1;42530 -1;42752 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10501 B12480.69;18750 B12480.70;20514 B12480.71;20562 B12480.72;21313 B12480.73;27344 B12480.139;29429 B12480.75;29507 B12480.76;31943 B12480.77;28612 B12480.78;30036 B12480.135;32923 B12480.80;34142 B12480.81;37333 B12480.82;37669 B12480.83;39542 B12480.84;40126 B12480.85;28799 B12480.86;32981 B12480.87;30102 B12480.88;34233 B12480.89;37400 B12480.140;39633 B12480.91;37712 B12480.92;40217 B12480.93;41035 B12480.94;41303 B12480.95;41377 B12480.141;41996 B12480.142;42163 B12480.98;42418 B12480.99;42530 B12480.100;42752 B12480.101"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10495 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-566573) 33554432, degreeTerms% "10495 1;10500 -1;19157 -1;20514 -1;21139 -1;21313 -1;27892 -1;29429 -1;31784 -1;31943 -1;27981 -1;30036 -1;33457 -1;34142 -1;35800 -1;37669 -1;39956 -1;40126 -1;32731 -1;32981 -1;33938 -1;34233 -1;39282 -1;39633 -1;40020 -1;40217 -1;41159 -1;41303 -1;41942 -1;41996 -1;42353 -1;42418 -1;42632 -1;42752 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10500 B12480.69;19157 B12480.102;20514 B12480.71;21139 B12480.143;21313 B12480.73;27892 B12480.104;29429 B12480.75;31784 B12480.105;31943 B12480.77;27981 B12480.106;30036 B12480.135;33457 B12480.107;34142 B12480.81;35800 B12480.108;37669 B12480.83;39956 B12480.109;40126 B12480.85;32731 B12480.110;32981 B12480.87;33938 B12480.144;34233 B12480.89;39282 B12480.112;39633 B12480.91;40020 B12480.113;40217 B12480.93;41159 B12480.133;41303 B12480.95;41942 B12480.134;41996 B12480.142;42353 B12480.116;42418 B12480.99;42632 B12480.117;42752 B12480.101"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10495 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-382427) 67108864, degreeTerms% "10495 1;10499 -1;19610 -1;20562 -1;21139 -1;21313 -1;29017 -1;29507 -1;31784 -1;31943 -1;32665 -1;32923 -1;33457 -1;34142 -1;39204 -1;39542 -1;39956 -1;40126 -1;29353 -1;30102 -1;33938 -1;34233 -1;37617 -1;37712 -1;40020 -1;40217 -1;41220 -1;41377 -1;41942 -1;41996 -1;42473 -1;42530 -1;42632 -1;42752 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10499 B12480.69;19610 B12480.118;20562 B12480.72;21139 B12480.143;21313 B12480.73;29017 B12480.119;29507 B12480.76;31784 B12480.105;31943 B12480.77;32665 B12480.120;32923 B12480.80;33457 B12480.107;34142 B12480.81;39204 B12480.121;39542 B12480.84;39956 B12480.109;40126 B12480.85;29353 B12480.122;30102 B12480.88;33938 B12480.144;34233 B12480.89;37617 B12480.123;37712 B12480.92;40020 B12480.113;40217 B12480.93;41220 B12480.124;41377 B12480.141;41942 B12480.134;41996 B12480.142;42473 B12480.125;42530 B12480.100;42632 B12480.117;42752 B12480.101"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10495 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (601673) 67108864, degreeTerms% "10495 1;10498 -1;25790 -1;27344 -1;27892 -1;29429 -1;29017 -1;29507 -1;31784 -1;31943 -1;33180 -1;37333 -1;35800 -1;37669 -1;39204 -1;39542 -1;39956 -1;40126 -1;37095 -1;37400 -1;39282 -1;39633 -1;37617 -1;37712 -1;40020 -1;40217 -1;42106 -1;42163 -1;42353 -1;42418 -1;42473 -1;42530 -1;42632 -1;42752 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10498 B12480.69;25790 B12480.126;27344 B12480.139;27892 B12480.104;29429 B12480.75;29017 B12480.119;29507 B12480.76;31784 B12480.105;31943 B12480.77;33180 B12480.127;37333 B12480.82;35800 B12480.108;37669 B12480.83;39204 B12480.121;39542 B12480.84;39956 B12480.109;40126 B12480.85;37095 B12480.128;37400 B12480.140;39282 B12480.112;39633 B12480.91;37617 B12480.123;37712 B12480.92;40020 B12480.113;40217 B12480.93;42106 B12480.129;42163 B12480.98;42353 B12480.116;42418 B12480.99;42473 B12480.125;42530 B12480.100;42632 B12480.117;42752 B12480.101"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10495 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-582531) 33554432, degreeTerms% "10495 1;10497 -1;26639 -1;28612 -1;27981 -1;30036 -1;32665 -1;32923 -1;33457 -1;34142 -1;33180 -1;37333 -1;35800 -1;37669 -1;39204 -1;39542 -1;39956 -1;40126 -1;39184 -1;41035 -1;41159 -1;41303 -1;41220 -1;41377 -1;41942 -1;41996 -1;42106 -1;42163 -1;42353 -1;42418 -1;42473 -1;42530 -1;42632 -1;42752 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10497 B12480.69;26639 B12480.130;28612 B12480.78;27981 B12480.106;30036 B12480.135;32665 B12480.120;32923 B12480.80;33457 B12480.107;34142 B12480.81;33180 B12480.127;37333 B12480.82;35800 B12480.108;37669 B12480.83;39204 B12480.121;39542 B12480.84;39956 B12480.109;40126 B12480.85;39184 B12480.131;41035 B12480.94;41159 B12480.133;41303 B12480.95;41220 B12480.124;41377 B12480.141;41942 B12480.134;41996 B12480.142;42106 B12480.129;42163 B12480.98;42353 B12480.116;42418 B12480.99;42473 B12480.125;42530 B12480.100;42632 B12480.117;42752 B12480.101"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10495 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-387271) 33554432, degreeTerms% "10495 1;10496 -1;28156 -1;28799 -1;32731 -1;32981 -1;29353 -1;30102 -1;33938 -1;34233 -1;37095 -1;37400 -1;39282 -1;39633 -1;37617 -1;37712 -1;40020 -1;40217 -1;39184 -1;41035 -1;41159 -1;41303 -1;41220 -1;41377 -1;41942 -1;41996 -1;42106 -1;42163 -1;42353 -1;42418 -1;42473 -1;42530 -1;42632 -1;42752 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10496 B12480.69;28156 B12480.132;28799 B12480.86;32731 B12480.110;32981 B12480.87;29353 B12480.122;30102 B12480.88;33938 B12480.144;34233 B12480.89;37095 B12480.128;37400 B12480.140;39282 B12480.112;39633 B12480.91;37617 B12480.123;37712 B12480.92;40020 B12480.113;40217 B12480.93;39184 B12480.131;41035 B12480.94;41159 B12480.133;41303 B12480.95;41220 B12480.124;41377 B12480.141;41942 B12480.134;41996 B12480.142;42106 B12480.129;42163 B12480.98;42353 B12480.116;42418 B12480.99;42473 B12480.125;42530 B12480.100;42632 B12480.117;42752 B12480.101"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10502 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-187007) 33554432, degreeTerms% "10502 1;10508 -1;18751 -1;20515 -1;20565 -1;21314 -1;27341 -1;29430 -1;29511 -1;31944 -1;28613 -1;30045 -1;32924 -1;34144 -1;37332 -1;37657 -1;39543 -1;40127 -1;28804 -1;32985 -1;30107 -1;34239 -1;37402 -1;39637 -1;37715 -1;40221 -1;41037 -1;41304 -1;41383 -1;41997 -1;42164 -1;42419 -1;42533 -1;42753 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10508 B12480.69;18751 B12480.70;20515 B12480.71;20565 B12480.72;21314 B12480.73;27341 B12480.139;29430 B12480.75;29511 B12480.76;31944 B12480.77;28613 B12480.78;30045 B12480.135;32924 B12480.80;34144 B12480.81;37332 B12480.82;37657 B12480.136;39543 B12480.84;40127 B12480.85;28804 B12480.86;32985 B12480.87;30107 B12480.88;34239 B12480.89;37402 B12480.140;39637 B12480.91;37715 B12480.92;40221 B12480.93;41037 B12480.94;41304 B12480.95;41383 B12480.141;41997 B12480.142;42164 B12480.98;42419 B12480.99;42533 B12480.100;42753 B12480.101"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10502 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-213775) 33554432, degreeTerms% "10502 1;10507 -1;19165 -1;20515 -1;21144 -1;21314 -1;27883 -1;29430 -1;31785 -1;31944 -1;27990 -1;30045 -1;33476 -1;34144 -1;35778 -1;37657 -1;39957 -1;40127 -1;32736 -1;32985 -1;33960 -1;34239 -1;39286 -1;39637 -1;40025 -1;40221 -1;41160 -1;41304 -1;41943 -1;41997 -1;42354 -1;42419 -1;42633 -1;42753 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10507 B12480.69;19165 B12480.102;20515 B12480.71;21144 B12480.103;21314 B12480.73;27883 B12480.104;29430 B12480.75;31785 B12480.105;31944 B12480.77;27990 B12480.106;30045 B12480.135;33476 B12480.107;34144 B12480.81;35778 B12480.108;37657 B12480.136;39957 B12480.109;40127 B12480.85;32736 B12480.110;32985 B12480.87;33960 B12480.111;34239 B12480.89;39286 B12480.112;39637 B12480.91;40025 B12480.113;40221 B12480.93;41160 B12480.133;41304 B12480.95;41943 B12480.134;41997 B12480.142;42354 B12480.116;42419 B12480.99;42633 B12480.117;42753 B12480.101"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10502 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-873545) 33554432, degreeTerms% "10502 1;10506 -1;19648 -1;20565 -1;21144 -1;21314 -1;29020 -1;29511 -1;31785 -1;31944 -1;32666 -1;32924 -1;33476 -1;34144 -1;39205 -1;39543 -1;39957 -1;40127 -1;29402 -1;30107 -1;33960 -1;34239 -1;37620 -1;37715 -1;40025 -1;40221 -1;41225 -1;41383 -1;41943 -1;41997 -1;42476 -1;42533 -1;42633 -1;42753 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10506 B12480.69;19648 B12480.118;20565 B12480.72;21144 B12480.103;21314 B12480.73;29020 B12480.119;29511 B12480.76;31785 B12480.105;31944 B12480.77;32666 B12480.120;32924 B12480.80;33476 B12480.107;34144 B12480.81;39205 B12480.121;39543 B12480.84;39957 B12480.109;40127 B12480.85;29402 B12480.122;30107 B12480.88;33960 B12480.111;34239 B12480.89;37620 B12480.123;37715 B12480.92;40025 B12480.113;40221 B12480.93;41225 B12480.124;41383 B12480.141;41943 B12480.134;41997 B12480.142;42476 B12480.125;42533 B12480.100;42633 B12480.117;42753 B12480.101"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10502 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (216661) 33554432, degreeTerms% "10502 1;10505 -1;25784 -1;27341 -1;27883 -1;29430 -1;29020 -1;29511 -1;31785 -1;31944 -1;33162 -1;37332 -1;35778 -1;37657 -1;39205 -1;39543 -1;39957 -1;40127 -1;37093 -1;37402 -1;39286 -1;39637 -1;37620 -1;37715 -1;40025 -1;40221 -1;42090 -1;42164 -1;42354 -1;42419 -1;42476 -1;42533 -1;42633 -1;42753 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10505 B12480.69;25784 B12480.126;27341 B12480.139;27883 B12480.104;29430 B12480.75;29020 B12480.119;29511 B12480.76;31785 B12480.105;31944 B12480.77;33162 B12480.127;37332 B12480.82;35778 B12480.108;37657 B12480.136;39205 B12480.121;39543 B12480.84;39957 B12480.109;40127 B12480.85;37093 B12480.138;37402 B12480.140;39286 B12480.112;39637 B12480.91;37620 B12480.123;37715 B12480.92;40025 B12480.113;40221 B12480.93;42090 B12480.137;42164 B12480.98;42354 B12480.116;42419 B12480.99;42476 B12480.125;42533 B12480.100;42633 B12480.117;42753 B12480.101"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10502 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (28835) 4194304, degreeTerms% "10502 1;10504 -1;26634 -1;28613 -1;27990 -1;30045 -1;32666 -1;32924 -1;33476 -1;34144 -1;33162 -1;37332 -1;35778 -1;37657 -1;39205 -1;39543 -1;39957 -1;40127 -1;39177 -1;41037 -1;41160 -1;41304 -1;41225 -1;41383 -1;41943 -1;41997 -1;42090 -1;42164 -1;42354 -1;42419 -1;42476 -1;42533 -1;42633 -1;42753 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10504 B12480.69;26634 B12480.130;28613 B12480.78;27990 B12480.106;30045 B12480.135;32666 B12480.120;32924 B12480.80;33476 B12480.107;34144 B12480.81;33162 B12480.127;37332 B12480.82;35778 B12480.108;37657 B12480.136;39205 B12480.121;39543 B12480.84;39957 B12480.109;40127 B12480.85;39177 B12480.131;41037 B12480.94;41160 B12480.133;41304 B12480.95;41225 B12480.124;41383 B12480.141;41943 B12480.134;41997 B12480.142;42090 B12480.137;42164 B12480.98;42354 B12480.116;42419 B12480.99;42476 B12480.125;42533 B12480.100;42633 B12480.117;42753 B12480.101"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10502 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (27997) 33554432, degreeTerms% "10502 1;10503 -1;28161 -1;28804 -1;32736 -1;32985 -1;29402 -1;30107 -1;33960 -1;34239 -1;37093 -1;37402 -1;39286 -1;39637 -1;37620 -1;37715 -1;40025 -1;40221 -1;39177 -1;41037 -1;41160 -1;41304 -1;41225 -1;41383 -1;41943 -1;41997 -1;42090 -1;42164 -1;42354 -1;42419 -1;42476 -1;42533 -1;42633 -1;42753 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10503 B12480.69;28161 B12480.132;28804 B12480.86;32736 B12480.110;32985 B12480.87;29402 B12480.122;30107 B12480.88;33960 B12480.111;34239 B12480.89;37093 B12480.138;37402 B12480.140;39286 B12480.112;39637 B12480.91;37620 B12480.123;37715 B12480.92;40025 B12480.113;40221 B12480.93;39177 B12480.131;41037 B12480.94;41160 B12480.133;41304 B12480.95;41225 B12480.124;41383 B12480.141;41943 B12480.134;41997 B12480.142;42090 B12480.137;42164 B12480.98;42354 B12480.116;42419 B12480.99;42476 B12480.125;42533 B12480.100;42633 B12480.117;42753 B12480.101"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10509 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2582621) 67108864, degreeTerms% "10509 1;10515 -1;18752 -1;20516 -1;20566 -1;21316 -1;27345 -1;29432 -1;29512 -1;31946 -1;28614 -1;30054 -1;32925 -1;34145 -1;37334 -1;37670 -1;39544 -1;40128 -1;28802 -1;32984 -1;30106 -1;34238 -1;37404 -1;39638 -1;37716 -1;40222 -1;41036 -1;41305 -1;41382 -1;41998 -1;42165 -1;42420 -1;42534 -1;42754 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10515 B12480.69;18752 B12480.70;20516 B12480.71;20566 B12480.72;21316 B12480.73;27345 B12480.139;29432 B12480.75;29512 B12480.76;31946 B12480.77;28614 B12480.78;30054 B12480.79;32925 B12480.80;34145 B12480.81;37334 B12480.82;37670 B12480.83;39544 B12480.84;40128 B12480.85;28802 B12480.86;32984 B12480.87;30106 B12480.88;34238 B12480.89;37404 B12480.140;39638 B12480.91;37716 B12480.92;40222 B12480.93;41036 B12480.94;41305 B12480.95;41382 B12480.141;41998 B12480.142;42165 B12480.98;42420 B12480.99;42534 B12480.100;42754 B12480.101"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows12560
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12576

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10509 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-122505) 16777216, degreeTerms% "10509 1;10514 -1;19172 -1;20516 -1;21152 -1;21316 -1;27907 -1;29432 -1;31787 -1;31946 -1;28005 -1;30054 -1;33484 -1;34145 -1;35793 -1;37670 -1;39958 -1;40128 -1;32734 -1;32984 -1;33959 -1;34238 -1;39287 -1;39638 -1;40026 -1;40222 -1;41161 -1;41305 -1;41944 -1;41998 -1;42355 -1;42420 -1;42634 -1;42754 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10514 B12480.69;19172 B12480.102;20516 B12480.71;21152 B12480.143;21316 B12480.73;27907 B12480.104;29432 B12480.75;31787 B12480.105;31946 B12480.77;28005 B12480.106;30054 B12480.79;33484 B12480.107;34145 B12480.81;35793 B12480.108;37670 B12480.83;39958 B12480.109;40128 B12480.85;32734 B12480.110;32984 B12480.87;33959 B12480.111;34238 B12480.89;39287 B12480.112;39638 B12480.91;40026 B12480.113;40222 B12480.93;41161 B12480.133;41305 B12480.95;41944 B12480.134;41998 B12480.142;42355 B12480.116;42420 B12480.99;42634 B12480.117;42754 B12480.101"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10509 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-369603) 16777216, degreeTerms% "10509 1;10513 -1;19649 -1;20566 -1;21152 -1;21316 -1;29021 -1;29512 -1;31787 -1;31946 -1;32667 -1;32925 -1;33484 -1;34145 -1;39206 -1;39544 -1;39958 -1;40128 -1;29400 -1;30106 -1;33959 -1;34238 -1;37621 -1;37716 -1;40026 -1;40222 -1;41224 -1;41382 -1;41944 -1;41998 -1;42477 -1;42534 -1;42634 -1;42754 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10513 B12480.69;19649 B12480.118;20566 B12480.72;21152 B12480.143;21316 B12480.73;29021 B12480.119;29512 B12480.76;31787 B12480.105;31946 B12480.77;32667 B12480.120;32925 B12480.80;33484 B12480.107;34145 B12480.81;39206 B12480.121;39544 B12480.84;39958 B12480.109;40128 B12480.85;29400 B12480.122;30106 B12480.88;33959 B12480.111;34238 B12480.89;37621 B12480.123;37716 B12480.92;40026 B12480.113;40222 B12480.93;41224 B12480.124;41382 B12480.141;41944 B12480.134;41998 B12480.142;42477 B12480.125;42534 B12480.100;42634 B12480.117;42754 B12480.101"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10509 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-132891) 8388608, degreeTerms% "10509 1;10512 -1;25791 -1;27345 -1;27907 -1;29432 -1;29021 -1;29512 -1;31787 -1;31946 -1;33179 -1;37334 -1;35793 -1;37670 -1;39206 -1;39544 -1;39958 -1;40128 -1;37095 -1;37404 -1;39287 -1;39638 -1;37621 -1;37716 -1;40026 -1;40222 -1;42106 -1;42165 -1;42355 -1;42420 -1;42477 -1;42534 -1;42634 -1;42754 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10512 B12480.69;25791 B12480.126;27345 B12480.139;27907 B12480.104;29432 B12480.75;29021 B12480.119;29512 B12480.76;31787 B12480.105;31946 B12480.77;33179 B12480.127;37334 B12480.82;35793 B12480.108;37670 B12480.83;39206 B12480.121;39544 B12480.84;39958 B12480.109;40128 B12480.85;37095 B12480.138;37404 B12480.140;39287 B12480.112;39638 B12480.91;37621 B12480.123;37716 B12480.92;40026 B12480.113;40222 B12480.93;42106 B12480.137;42165 B12480.98;42355 B12480.116;42420 B12480.99;42477 B12480.125;42534 B12480.100;42634 B12480.117;42754 B12480.101"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10509 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-3286137) 67108864, degreeTerms% "10509 1;10511 -1;26643 -1;28614 -1;28005 -1;30054 -1;32667 -1;32925 -1;33484 -1;34145 -1;33179 -1;37334 -1;35793 -1;37670 -1;39206 -1;39544 -1;39958 -1;40128 -1;39159 -1;41036 -1;41161 -1;41305 -1;41224 -1;41382 -1;41944 -1;41998 -1;42106 -1;42165 -1;42355 -1;42420 -1;42477 -1;42534 -1;42634 -1;42754 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10511 B12480.69;26643 B12480.130;28614 B12480.78;28005 B12480.106;30054 B12480.79;32667 B12480.120;32925 B12480.80;33484 B12480.107;34145 B12480.81;33179 B12480.127;37334 B12480.82;35793 B12480.108;37670 B12480.83;39206 B12480.121;39544 B12480.84;39958 B12480.109;40128 B12480.85;39159 B12480.131;41036 B12480.94;41161 B12480.133;41305 B12480.95;41224 B12480.124;41382 B12480.141;41944 B12480.134;41998 B12480.142;42106 B12480.137;42165 B12480.98;42355 B12480.116;42420 B12480.99;42477 B12480.125;42534 B12480.100;42634 B12480.117;42754 B12480.101"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10509 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-3044673) 67108864, degreeTerms% "10509 1;10510 -1;28159 -1;28802 -1;32734 -1;32984 -1;29400 -1;30106 -1;33959 -1;34238 -1;37095 -1;37404 -1;39287 -1;39638 -1;37621 -1;37716 -1;40026 -1;40222 -1;39159 -1;41036 -1;41161 -1;41305 -1;41224 -1;41382 -1;41944 -1;41998 -1;42106 -1;42165 -1;42355 -1;42420 -1;42477 -1;42534 -1;42634 -1;42754 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10510 B12480.69;28159 B12480.132;28802 B12480.86;32734 B12480.110;32984 B12480.87;29400 B12480.122;30106 B12480.88;33959 B12480.111;34238 B12480.89;37095 B12480.138;37404 B12480.140;39287 B12480.112;39638 B12480.91;37621 B12480.123;37716 B12480.92;40026 B12480.113;40222 B12480.93;39159 B12480.131;41036 B12480.94;41161 B12480.133;41305 B12480.95;41224 B12480.124;41382 B12480.141;41944 B12480.134;41998 B12480.142;42106 B12480.137;42165 B12480.98;42355 B12480.116;42420 B12480.99;42477 B12480.125;42534 B12480.100;42634 B12480.117;42754 B12480.101"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10516 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1056193) 33554432, degreeTerms% "10516 1;10522 -1;18753 -1;20517 -1;20563 -1;21317 -1;27342 -1;29433 -1;29508 -1;31947 -1;28617 -1;30056 -1;32927 -1;34148 -1;37335 -1;37673 -1;39546 -1;40132 -1;28800 -1;32982 -1;30104 -1;34235 -1;37399 -1;39634 -1;37713 -1;40218 -1;41039 -1;41309 -1;41378 -1;41999 -1;42166 -1;42421 -1;42531 -1;42755 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10522 B12480.69;18753 B12480.70;20517 B12480.71;20563 B12480.72;21317 B12480.73;27342 B12480.139;29433 B12480.75;29508 B12480.76;31947 B12480.77;28617 B12480.78;30056 B12480.79;32927 B12480.80;34148 B12480.81;37335 B12480.82;37673 B12480.83;39546 B12480.84;40132 B12480.85;28800 B12480.86;32982 B12480.87;30104 B12480.88;34235 B12480.89;37399 B12480.140;39634 B12480.91;37713 B12480.92;40218 B12480.93;41039 B12480.94;41309 B12480.95;41378 B12480.141;41999 B12480.142;42166 B12480.98;42421 B12480.99;42531 B12480.100;42755 B12480.101"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10516 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-266315) 4194304, degreeTerms% "10516 1;10521 -1;19186 -1;20517 -1;21158 -1;21317 -1;27916 -1;29433 -1;31788 -1;31947 -1;28020 -1;30056 -1;33501 -1;34148 -1;35808 -1;37673 -1;39960 -1;40132 -1;32732 -1;32982 -1;33956 -1;34235 -1;39283 -1;39634 -1;40022 -1;40218 -1;41165 -1;41309 -1;41949 -1;41999 -1;42356 -1;42421 -1;42635 -1;42755 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10521 B12480.69;19186 B12480.102;20517 B12480.71;21158 B12480.103;21317 B12480.73;27916 B12480.104;29433 B12480.75;31788 B12480.105;31947 B12480.77;28020 B12480.106;30056 B12480.79;33501 B12480.107;34148 B12480.81;35808 B12480.108;37673 B12480.83;39960 B12480.109;40132 B12480.85;32732 B12480.110;32982 B12480.87;33956 B12480.111;34235 B12480.89;39283 B12480.112;39634 B12480.91;40022 B12480.113;40218 B12480.93;41165 B12480.133;41309 B12480.95;41949 B12480.134;41999 B12480.142;42356 B12480.116;42421 B12480.99;42635 B12480.117;42755 B12480.101"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10516 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-104205) 4194304, degreeTerms% "10516 1;10520 -1;19619 -1;20563 -1;21158 -1;21317 -1;29007 -1;29508 -1;31788 -1;31947 -1;32670 -1;32927 -1;33501 -1;34148 -1;39208 -1;39546 -1;39960 -1;40132 -1;29363 -1;30104 -1;33956 -1;34235 -1;37606 -1;37713 -1;40022 -1;40218 -1;41223 -1;41378 -1;41949 -1;41999 -1;42474 -1;42531 -1;42635 -1;42755 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10520 B12480.69;19619 B12480.118;20563 B12480.72;21158 B12480.103;21317 B12480.73;29007 B12480.145;29508 B12480.76;31788 B12480.105;31947 B12480.77;32670 B12480.120;32927 B12480.80;33501 B12480.107;34148 B12480.81;39208 B12480.121;39546 B12480.84;39960 B12480.109;40132 B12480.85;29363 B12480.122;30104 B12480.88;33956 B12480.111;34235 B12480.89;37606 B12480.146;37713 B12480.92;40022 B12480.113;40218 B12480.93;41223 B12480.124;41378 B12480.141;41949 B12480.134;41999 B12480.142;42474 B12480.125;42531 B12480.100;42635 B12480.117;42755 B12480.101"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10516 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-221771) 33554432, degreeTerms% "10516 1;10519 -1;25785 -1;27342 -1;27916 -1;29433 -1;29007 -1;29508 -1;31788 -1;31947 -1;33173 -1;37335 -1;35808 -1;37673 -1;39208 -1;39546 -1;39960 -1;40132 -1;37092 -1;37399 -1;39283 -1;39634 -1;37606 -1;37713 -1;40022 -1;40218 -1;42103 -1;42166 -1;42356 -1;42421 -1;42474 -1;42531 -1;42635 -1;42755 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10519 B12480.69;25785 B12480.126;27342 B12480.139;27916 B12480.104;29433 B12480.75;29007 B12480.145;29508 B12480.76;31788 B12480.105;31947 B12480.77;33173 B12480.127;37335 B12480.82;35808 B12480.108;37673 B12480.83;39208 B12480.121;39546 B12480.84;39960 B12480.109;40132 B12480.85;37092 B12480.138;37399 B12480.140;39283 B12480.112;39634 B12480.91;37606 B12480.146;37713 B12480.92;40022 B12480.113;40218 B12480.93;42103 B12480.137;42166 B12480.98;42356 B12480.116;42421 B12480.99;42474 B12480.125;42531 B12480.100;42635 B12480.117;42755 B12480.101"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10516 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-420231) 33554432, degreeTerms% "10516 1;10518 -1;26648 -1;28617 -1;28020 -1;30056 -1;32670 -1;32927 -1;33501 -1;34148 -1;33173 -1;37335 -1;35808 -1;37673 -1;39208 -1;39546 -1;39960 -1;40132 -1;39187 -1;41039 -1;41165 -1;41309 -1;41223 -1;41378 -1;41949 -1;41999 -1;42103 -1;42166 -1;42356 -1;42421 -1;42474 -1;42531 -1;42635 -1;42755 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10518 B12480.69;26648 B12480.130;28617 B12480.78;28020 B12480.106;30056 B12480.79;32670 B12480.120;32927 B12480.80;33501 B12480.107;34148 B12480.81;33173 B12480.127;37335 B12480.82;35808 B12480.108;37673 B12480.83;39208 B12480.121;39546 B12480.84;39960 B12480.109;40132 B12480.85;39187 B12480.131;41039 B12480.94;41165 B12480.133;41309 B12480.95;41223 B12480.124;41378 B12480.141;41949 B12480.134;41999 B12480.142;42103 B12480.137;42166 B12480.98;42356 B12480.116;42421 B12480.99;42474 B12480.125;42531 B12480.100;42635 B12480.117;42755 B12480.101"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10516 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-182007) 8388608, degreeTerms% "10516 1;10517 -1;28157 -1;28800 -1;32732 -1;32982 -1;29363 -1;30104 -1;33956 -1;34235 -1;37092 -1;37399 -1;39283 -1;39634 -1;37606 -1;37713 -1;40022 -1;40218 -1;39187 -1;41039 -1;41165 -1;41309 -1;41223 -1;41378 -1;41949 -1;41999 -1;42103 -1;42166 -1;42356 -1;42421 -1;42474 -1;42531 -1;42635 -1;42755 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10517 B12480.69;28157 B12480.132;28800 B12480.86;32732 B12480.110;32982 B12480.87;29363 B12480.122;30104 B12480.88;33956 B12480.111;34235 B12480.89;37092 B12480.138;37399 B12480.140;39283 B12480.112;39634 B12480.91;37606 B12480.146;37713 B12480.92;40022 B12480.113;40218 B12480.93;39187 B12480.131;41039 B12480.94;41165 B12480.133;41309 B12480.95;41223 B12480.124;41378 B12480.141;41949 B12480.134;41999 B12480.142;42103 B12480.137;42166 B12480.98;42356 B12480.116;42421 B12480.99;42474 B12480.125;42531 B12480.100;42635 B12480.117;42755 B12480.101"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10523 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-266727) 4194304, degreeTerms% "10523 1;10529 -1;18754 -1;20518 -1;20564 -1;21319 -1;27346 -1;29434 -1;29510 -1;31949 -1;28615 -1;30055 -1;32926 -1;34147 -1;37337 -1;37674 -1;39547 -1;40133 -1;28801 -1;32983 -1;30105 -1;34236 -1;37401 -1;39635 -1;37714 -1;40219 -1;41038 -1;41308 -1;41379 -1;42000 -1;42167 -1;42422 -1;42532 -1;42756 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10529 B12480.69;18754 B12480.70;20518 B12480.71;20564 B12480.72;21319 B12480.73;27346 B12480.139;29434 B12480.75;29510 B12480.76;31949 B12480.77;28615 B12480.78;30055 B12480.79;32926 B12480.80;34147 B12480.81;37337 B12480.82;37674 B12480.83;39547 B12480.84;40133 B12480.85;28801 B12480.86;32983 B12480.87;30105 B12480.88;34236 B12480.89;37401 B12480.140;39635 B12480.91;37714 B12480.92;40219 B12480.93;41038 B12480.94;41308 B12480.95;41379 B12480.141;42000 B12480.142;42167 B12480.98;42422 B12480.99;42532 B12480.100;42756 B12480.101"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10523 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-4772135) 67108864, degreeTerms% "10523 1;10528 -1;19187 -1;20518 -1;21159 -1;21319 -1;27918 -1;29434 -1;31790 -1;31949 -1;28018 -1;30055 -1;33499 -1;34147 -1;35810 -1;37674 -1;39961 -1;40133 -1;32733 -1;32983 -1;33957 -1;34236 -1;39284 -1;39635 -1;40023 -1;40219 -1;41164 -1;41308 -1;41948 -1;42000 -1;42357 -1;42422 -1;42636 -1;42756 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10528 B12480.69;19187 B12480.102;20518 B12480.71;21159 B12480.103;21319 B12480.73;27918 B12480.104;29434 B12480.75;31790 B12480.105;31949 B12480.77;28018 B12480.106;30055 B12480.79;33499 B12480.107;34147 B12480.81;35810 B12480.108;37674 B12480.83;39961 B12480.109;40133 B12480.85;32733 B12480.110;32983 B12480.87;33957 B12480.111;34236 B12480.89;39284 B12480.112;39635 B12480.91;40023 B12480.113;40219 B12480.93;41164 B12480.133;41308 B12480.95;41948 B12480.134;42000 B12480.142;42357 B12480.116;42422 B12480.99;42636 B12480.117;42756 B12480.101"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10523 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-3693061) 67108864, degreeTerms% "10523 1;10527 -1;19627 -1;20564 -1;21159 -1;21319 -1;29019 -1;29510 -1;31790 -1;31949 -1;32668 -1;32926 -1;33499 -1;34147 -1;39209 -1;39547 -1;39961 -1;40133 -1;29380 -1;30105 -1;33957 -1;34236 -1;37619 -1;37714 -1;40023 -1;40219 -1;41222 -1;41379 -1;41948 -1;42000 -1;42475 -1;42532 -1;42636 -1;42756 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10527 B12480.69;19627 B12480.118;20564 B12480.72;21159 B12480.103;21319 B12480.73;29019 B12480.119;29510 B12480.76;31790 B12480.105;31949 B12480.77;32668 B12480.120;32926 B12480.80;33499 B12480.107;34147 B12480.81;39209 B12480.121;39547 B12480.84;39961 B12480.109;40133 B12480.85;29380 B12480.122;30105 B12480.88;33957 B12480.111;34236 B12480.89;37619 B12480.123;37714 B12480.92;40023 B12480.113;40219 B12480.93;41222 B12480.124;41379 B12480.141;41948 B12480.134;42000 B12480.142;42475 B12480.125;42532 B12480.100;42636 B12480.117;42756 B12480.101"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10523 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (280919) 67108864, degreeTerms% "10523 1;10526 -1;25792 -1;27346 -1;27918 -1;29434 -1;29019 -1;29510 -1;31790 -1;31949 -1;33176 -1;37337 -1;35810 -1;37674 -1;39209 -1;39547 -1;39961 -1;40133 -1;37096 -1;37401 -1;39284 -1;39635 -1;37619 -1;37714 -1;40023 -1;40219 -1;42105 -1;42167 -1;42357 -1;42422 -1;42475 -1;42532 -1;42636 -1;42756 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10526 B12480.69;25792 B12480.126;27346 B12480.139;27918 B12480.104;29434 B12480.75;29019 B12480.119;29510 B12480.76;31790 B12480.105;31949 B12480.77;33176 B12480.127;37337 B12480.82;35810 B12480.108;37674 B12480.83;39209 B12480.121;39547 B12480.84;39961 B12480.109;40133 B12480.85;37096 B12480.128;37401 B12480.140;39284 B12480.112;39635 B12480.91;37619 B12480.123;37714 B12480.92;40023 B12480.113;40219 B12480.93;42105 B12480.137;42167 B12480.98;42357 B12480.116;42422 B12480.99;42475 B12480.125;42532 B12480.100;42636 B12480.117;42756 B12480.101"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10523 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1189575) 67108864, degreeTerms% "10523 1;10525 -1;26613 -1;28615 -1;28018 -1;30055 -1;32668 -1;32926 -1;33499 -1;34147 -1;33176 -1;37337 -1;35810 -1;37674 -1;39209 -1;39547 -1;39961 -1;40133 -1;39142 -1;41038 -1;41164 -1;41308 -1;41222 -1;41379 -1;41948 -1;42000 -1;42105 -1;42167 -1;42357 -1;42422 -1;42475 -1;42532 -1;42636 -1;42756 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10525 B12480.69;26613 B12480.130;28615 B12480.78;28018 B12480.106;30055 B12480.79;32668 B12480.120;32926 B12480.80;33499 B12480.107;34147 B12480.81;33176 B12480.127;37337 B12480.82;35810 B12480.108;37674 B12480.83;39209 B12480.121;39547 B12480.84;39961 B12480.109;40133 B12480.85;39142 B12480.131;41038 B12480.94;41164 B12480.133;41308 B12480.95;41222 B12480.124;41379 B12480.141;41948 B12480.134;42000 B12480.142;42105 B12480.137;42167 B12480.98;42357 B12480.116;42422 B12480.99;42475 B12480.125;42532 B12480.100;42636 B12480.117;42756 B12480.101"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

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

end EN.Certificate.ReplayDegreeRows.Rows12576
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12592

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10523 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1730797) 67108864, degreeTerms% "10523 1;10524 -1;28158 -1;28801 -1;32733 -1;32983 -1;29380 -1;30105 -1;33957 -1;34236 -1;37096 -1;37401 -1;39284 -1;39635 -1;37619 -1;37714 -1;40023 -1;40219 -1;39142 -1;41038 -1;41164 -1;41308 -1;41222 -1;41379 -1;41948 -1;42000 -1;42105 -1;42167 -1;42357 -1;42422 -1;42475 -1;42532 -1;42636 -1;42756 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10524 B12480.69;28158 B12480.132;28801 B12480.86;32733 B12480.110;32983 B12480.87;29380 B12480.122;30105 B12480.88;33957 B12480.111;34236 B12480.89;37096 B12480.128;37401 B12480.140;39284 B12480.112;39635 B12480.91;37619 B12480.123;37714 B12480.92;40023 B12480.113;40219 B12480.93;39142 B12480.131;41038 B12480.94;41164 B12480.133;41308 B12480.95;41222 B12480.124;41379 B12480.141;41948 B12480.134;42000 B12480.142;42105 B12480.137;42167 B12480.98;42357 B12480.116;42422 B12480.99;42475 B12480.125;42532 B12480.100;42636 B12480.117;42756 B12480.101"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10530 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1042947) 33554432, degreeTerms% "10530 1;10536 -1;18755 -1;20519 -1;20574 -1;21320 -1;27347 -1;29446 -1;29533 -1;31951 -1;28599 -1;30031 -1;32910 -1;34129 -1;37339 -1;37675 -1;39550 -1;40134 -1;28813 -1;32987 -1;30109 -1;34241 -1;37416 -1;39651 -1;37724 -1;40231 -1;41015 -1;41289 -1;41374 -1;41989 -1;42168 -1;42423 -1;42544 -1;42757 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10536 B12480.69;18755 B12480.70;20519 B12480.71;20574 B12480.72;21320 B12480.73;27347 B12480.74;29446 B12480.75;29533 B12480.76;31951 B12480.77;28599 B12480.78;30031 B12480.79;32910 B12480.80;34129 B12480.81;37339 B12480.82;37675 B12480.83;39550 B12480.84;40134 B12480.85;28813 B12480.86;32987 B12480.87;30109 B12480.88;34241 B12480.89;37416 B12480.90;39651 B12480.91;37724 B12480.92;40231 B12480.93;41015 B12480.94;41289 B12480.95;41374 B12480.96;41989 B12480.97;42168 B12480.98;42423 B12480.99;42544 B12480.100;42757 B12480.101"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10530 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2019063) 67108864, degreeTerms% "10530 1;10535 -1;19188 -1;20519 -1;21161 -1;21320 -1;27919 -1;29446 -1;31792 -1;31951 -1;28010 -1;30031 -1;33490 -1;34129 -1;35818 -1;37675 -1;39962 -1;40134 -1;32738 -1;32987 -1;33962 -1;34241 -1;39300 -1;39651 -1;40040 -1;40231 -1;41150 -1;41289 -1;41932 -1;41989 -1;42358 -1;42423 -1;42637 -1;42757 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10535 B12480.69;19188 B12480.102;20519 B12480.71;21161 B12480.103;21320 B12480.73;27919 B12480.104;29446 B12480.75;31792 B12480.105;31951 B12480.77;28010 B12480.106;30031 B12480.79;33490 B12480.107;34129 B12480.81;35818 B12480.108;37675 B12480.83;39962 B12480.109;40134 B12480.85;32738 B12480.110;32987 B12480.87;33962 B12480.111;34241 B12480.89;39300 B12480.112;39651 B12480.91;40040 B12480.113;40231 B12480.93;41150 B12480.114;41289 B12480.95;41932 B12480.115;41989 B12480.97;42358 B12480.116;42423 B12480.99;42637 B12480.117;42757 B12480.101"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10530 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-174525) 16777216, degreeTerms% "10530 1;10534 -1;19654 -1;20574 -1;21161 -1;21320 -1;29030 -1;29533 -1;31792 -1;31951 -1;32653 -1;32910 -1;33490 -1;34129 -1;39212 -1;39550 -1;39962 -1;40134 -1;29403 -1;30109 -1;33962 -1;34241 -1;37632 -1;37724 -1;40040 -1;40231 -1;41209 -1;41374 -1;41932 -1;41989 -1;42487 -1;42544 -1;42637 -1;42757 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10534 B12480.69;19654 B12480.118;20574 B12480.72;21161 B12480.103;21320 B12480.73;29030 B12480.119;29533 B12480.76;31792 B12480.105;31951 B12480.77;32653 B12480.120;32910 B12480.80;33490 B12480.107;34129 B12480.81;39212 B12480.121;39550 B12480.84;39962 B12480.109;40134 B12480.85;29403 B12480.122;30109 B12480.88;33962 B12480.111;34241 B12480.89;37632 B12480.123;37724 B12480.92;40040 B12480.113;40231 B12480.93;41209 B12480.124;41374 B12480.96;41932 B12480.115;41989 B12480.97;42487 B12480.125;42544 B12480.100;42637 B12480.117;42757 B12480.101"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10530 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1259937) 33554432, degreeTerms% "10530 1;10533 -1;25823 -1;27347 -1;27919 -1;29446 -1;29030 -1;29533 -1;31792 -1;31951 -1;33199 -1;37339 -1;35818 -1;37675 -1;39212 -1;39550 -1;39962 -1;40134 -1;37115 -1;37416 -1;39300 -1;39651 -1;37632 -1;37724 -1;40040 -1;40231 -1;42107 -1;42168 -1;42358 -1;42423 -1;42487 -1;42544 -1;42637 -1;42757 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10533 B12480.69;25823 B12480.126;27347 B12480.74;27919 B12480.104;29446 B12480.75;29030 B12480.119;29533 B12480.76;31792 B12480.105;31951 B12480.77;33199 B12480.127;37339 B12480.82;35818 B12480.108;37675 B12480.83;39212 B12480.121;39550 B12480.84;39962 B12480.109;40134 B12480.85;37115 B12480.128;37416 B12480.90;39300 B12480.112;39651 B12480.91;37632 B12480.123;37724 B12480.92;40040 B12480.113;40231 B12480.93;42107 B12480.129;42168 B12480.98;42358 B12480.116;42423 B12480.99;42487 B12480.125;42544 B12480.100;42637 B12480.117;42757 B12480.101"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10530 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-653625) 33554432, degreeTerms% "10530 1;10532 -1;26597 -1;28599 -1;28010 -1;30031 -1;32653 -1;32910 -1;33490 -1;34129 -1;33199 -1;37339 -1;35818 -1;37675 -1;39212 -1;39550 -1;39962 -1;40134 -1;39123 -1;41015 -1;41150 -1;41289 -1;41209 -1;41374 -1;41932 -1;41989 -1;42107 -1;42168 -1;42358 -1;42423 -1;42487 -1;42544 -1;42637 -1;42757 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10532 B12480.69;26597 B12480.130;28599 B12480.78;28010 B12480.106;30031 B12480.79;32653 B12480.120;32910 B12480.80;33490 B12480.107;34129 B12480.81;33199 B12480.127;37339 B12480.82;35818 B12480.108;37675 B12480.83;39212 B12480.121;39550 B12480.84;39962 B12480.109;40134 B12480.85;39123 B12480.131;41015 B12480.94;41150 B12480.114;41289 B12480.95;41209 B12480.124;41374 B12480.96;41932 B12480.115;41989 B12480.97;42107 B12480.129;42168 B12480.98;42358 B12480.116;42423 B12480.99;42487 B12480.125;42544 B12480.100;42637 B12480.117;42757 B12480.101"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10530 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-72675) 8388608, degreeTerms% "10530 1;10531 -1;28162 -1;28813 -1;32738 -1;32987 -1;29403 -1;30109 -1;33962 -1;34241 -1;37115 -1;37416 -1;39300 -1;39651 -1;37632 -1;37724 -1;40040 -1;40231 -1;39123 -1;41015 -1;41150 -1;41289 -1;41209 -1;41374 -1;41932 -1;41989 -1;42107 -1;42168 -1;42358 -1;42423 -1;42487 -1;42544 -1;42637 -1;42757 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10531 B12480.69;28162 B12480.132;28813 B12480.86;32738 B12480.110;32987 B12480.87;29403 B12480.122;30109 B12480.88;33962 B12480.111;34241 B12480.89;37115 B12480.128;37416 B12480.90;39300 B12480.112;39651 B12480.91;37632 B12480.123;37724 B12480.92;40040 B12480.113;40231 B12480.93;39123 B12480.131;41015 B12480.94;41150 B12480.114;41289 B12480.95;41209 B12480.124;41374 B12480.96;41932 B12480.115;41989 B12480.97;42107 B12480.129;42168 B12480.98;42358 B12480.116;42423 B12480.99;42487 B12480.125;42544 B12480.100;42637 B12480.117;42757 B12480.101"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10537 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (256635) 16777216, degreeTerms% "10537 1;10543 -1;18756 -1;20520 -1;20568 -1;21321 -1;27348 -1;29447 -1;29525 -1;31952 -1;28602 -1;30034 -1;32913 -1;34131 -1;37341 -1;37676 -1;39551 -1;40135 -1;28779 -1;32971 -1;30082 -1;34222 -1;37408 -1;39642 -1;37718 -1;40224 -1;41016 -1;41291 -1;41369 -1;41991 -1;42169 -1;42424 -1;42536 -1;42758 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10543 B12480.69;18756 B12480.70;20520 B12480.71;20568 B12480.72;21321 B12480.73;27348 B12480.139;29447 B12480.75;29525 B12480.76;31952 B12480.77;28602 B12480.78;30034 B12480.79;32913 B12480.80;34131 B12480.81;37341 B12480.82;37676 B12480.83;39551 B12480.84;40135 B12480.85;28779 B12480.86;32971 B12480.87;30082 B12480.88;34222 B12480.89;37408 B12480.140;39642 B12480.91;37718 B12480.92;40224 B12480.93;41016 B12480.94;41291 B12480.95;41369 B12480.96;41991 B12480.97;42169 B12480.98;42424 B12480.99;42536 B12480.100;42758 B12480.101"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10537 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-73655) 16777216, degreeTerms% "10537 1;10542 -1;19189 -1;20520 -1;21162 -1;21321 -1;27920 -1;29447 -1;31793 -1;31952 -1;28012 -1;30034 -1;33492 -1;34131 -1;35820 -1;37676 -1;39963 -1;40135 -1;32721 -1;32971 -1;33946 -1;34222 -1;39291 -1;39642 -1;40030 -1;40224 -1;41151 -1;41291 -1;41933 -1;41991 -1;42359 -1;42424 -1;42638 -1;42758 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10542 B12480.69;19189 B12480.102;20520 B12480.71;21162 B12480.103;21321 B12480.73;27920 B12480.104;29447 B12480.75;31793 B12480.105;31952 B12480.77;28012 B12480.106;30034 B12480.79;33492 B12480.107;34131 B12480.81;35820 B12480.108;37676 B12480.83;39963 B12480.109;40135 B12480.85;32721 B12480.110;32971 B12480.87;33946 B12480.111;34222 B12480.89;39291 B12480.112;39642 B12480.91;40030 B12480.113;40224 B12480.93;41151 B12480.114;41291 B12480.95;41933 B12480.115;41991 B12480.97;42359 B12480.116;42424 B12480.99;42638 B12480.117;42758 B12480.101"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10537 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-899951) 67108864, degreeTerms% "10537 1;10541 -1;19651 -1;20568 -1;21162 -1;21321 -1;29024 -1;29525 -1;31793 -1;31952 -1;32655 -1;32913 -1;33492 -1;34131 -1;39213 -1;39551 -1;39963 -1;40135 -1;29388 -1;30082 -1;33946 -1;34222 -1;37625 -1;37718 -1;40030 -1;40224 -1;41199 -1;41369 -1;41933 -1;41991 -1;42479 -1;42536 -1;42638 -1;42758 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10541 B12480.69;19651 B12480.118;20568 B12480.72;21162 B12480.103;21321 B12480.73;29024 B12480.119;29525 B12480.76;31793 B12480.105;31952 B12480.77;32655 B12480.120;32913 B12480.80;33492 B12480.107;34131 B12480.81;39213 B12480.121;39551 B12480.84;39963 B12480.109;40135 B12480.85;29388 B12480.122;30082 B12480.88;33946 B12480.111;34222 B12480.89;37625 B12480.123;37718 B12480.92;40030 B12480.113;40224 B12480.93;41199 B12480.124;41369 B12480.96;41933 B12480.115;41991 B12480.97;42479 B12480.125;42536 B12480.100;42638 B12480.117;42758 B12480.101"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10537 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1187683) 67108864, degreeTerms% "10537 1;10540 -1;25824 -1;27348 -1;27920 -1;29447 -1;29024 -1;29525 -1;31793 -1;31952 -1;33205 -1;37341 -1;35820 -1;37676 -1;39213 -1;39551 -1;39963 -1;40135 -1;37099 -1;37408 -1;39291 -1;39642 -1;37625 -1;37718 -1;40030 -1;40224 -1;42108 -1;42169 -1;42359 -1;42424 -1;42479 -1;42536 -1;42638 -1;42758 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10540 B12480.69;25824 B12480.126;27348 B12480.139;27920 B12480.104;29447 B12480.75;29024 B12480.119;29525 B12480.76;31793 B12480.105;31952 B12480.77;33205 B12480.127;37341 B12480.82;35820 B12480.108;37676 B12480.83;39213 B12480.121;39551 B12480.84;39963 B12480.109;40135 B12480.85;37099 B12480.128;37408 B12480.140;39291 B12480.112;39642 B12480.91;37625 B12480.123;37718 B12480.92;40030 B12480.113;40224 B12480.93;42108 B12480.129;42169 B12480.98;42359 B12480.116;42424 B12480.99;42479 B12480.125;42536 B12480.100;42638 B12480.117;42758 B12480.101"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10537 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-264673) 16777216, degreeTerms% "10537 1;10539 -1;26605 -1;28602 -1;28012 -1;30034 -1;32655 -1;32913 -1;33492 -1;34131 -1;33205 -1;37341 -1;35820 -1;37676 -1;39213 -1;39551 -1;39963 -1;40135 -1;39127 -1;41016 -1;41151 -1;41291 -1;41199 -1;41369 -1;41933 -1;41991 -1;42108 -1;42169 -1;42359 -1;42424 -1;42479 -1;42536 -1;42638 -1;42758 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10539 B12480.69;26605 B12480.130;28602 B12480.78;28012 B12480.106;30034 B12480.79;32655 B12480.120;32913 B12480.80;33492 B12480.107;34131 B12480.81;33205 B12480.127;37341 B12480.82;35820 B12480.108;37676 B12480.83;39213 B12480.121;39551 B12480.84;39963 B12480.109;40135 B12480.85;39127 B12480.131;41016 B12480.94;41151 B12480.114;41291 B12480.95;41199 B12480.124;41369 B12480.96;41933 B12480.115;41991 B12480.97;42108 B12480.129;42169 B12480.98;42359 B12480.116;42424 B12480.99;42479 B12480.125;42536 B12480.100;42638 B12480.117;42758 B12480.101"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10537 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2864883) 67108864, degreeTerms% "10537 1;10538 -1;28138 -1;28779 -1;32721 -1;32971 -1;29388 -1;30082 -1;33946 -1;34222 -1;37099 -1;37408 -1;39291 -1;39642 -1;37625 -1;37718 -1;40030 -1;40224 -1;39127 -1;41016 -1;41151 -1;41291 -1;41199 -1;41369 -1;41933 -1;41991 -1;42108 -1;42169 -1;42359 -1;42424 -1;42479 -1;42536 -1;42638 -1;42758 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10538 B12480.69;28138 B12480.132;28779 B12480.86;32721 B12480.110;32971 B12480.87;29388 B12480.122;30082 B12480.88;33946 B12480.111;34222 B12480.89;37099 B12480.128;37408 B12480.140;39291 B12480.112;39642 B12480.91;37625 B12480.123;37718 B12480.92;40030 B12480.113;40224 B12480.93;39127 B12480.131;41016 B12480.94;41151 B12480.114;41291 B12480.95;41199 B12480.124;41369 B12480.96;41933 B12480.115;41991 B12480.97;42108 B12480.129;42169 B12480.98;42359 B12480.116;42424 B12480.99;42479 B12480.125;42536 B12480.100;42638 B12480.117;42758 B12480.101"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10544 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (150007) 67108864, degreeTerms% "10544 1;10550 -1;18758 -1;20521 -1;20576 -1;21322 -1;27350 -1;29448 -1;29534 -1;31953 -1;28603 -1;30035 -1;32914 -1;34132 -1;37343 -1;37677 -1;39552 -1;40137 -1;28814 -1;32988 -1;30110 -1;34242 -1;37417 -1;39652 -1;37725 -1;40232 -1;41018 -1;41293 -1;41376 -1;41993 -1;42173 -1;42427 -1;42546 -1;42759 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10550 B12480.69;18758 B12480.70;20521 B12480.71;20576 B12480.72;21322 B12480.73;27350 B12480.74;29448 B12480.75;29534 B12480.76;31953 B12480.77;28603 B12480.78;30035 B12480.79;32914 B12480.80;34132 B12480.81;37343 B12480.82;37677 B12480.83;39552 B12480.84;40137 B12480.85;28814 B12480.86;32988 B12480.87;30110 B12480.88;34242 B12480.89;37417 B12480.90;39652 B12480.91;37725 B12480.92;40232 B12480.93;41018 B12480.94;41293 B12480.95;41376 B12480.96;41993 B12480.97;42173 B12480.98;42427 B12480.99;42546 B12480.100;42759 B12480.101"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10544 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-902173) 33554432, degreeTerms% "10544 1;10549 -1;19158 -1;20521 -1;21140 -1;21322 -1;27893 -1;29448 -1;31794 -1;31953 -1;27980 -1;30035 -1;33456 -1;34132 -1;35803 -1;37677 -1;39964 -1;40137 -1;32739 -1;32988 -1;33939 -1;34242 -1;39301 -1;39652 -1;40041 -1;40232 -1;41152 -1;41293 -1;41934 -1;41993 -1;42362 -1;42427 -1;42639 -1;42759 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10549 B12480.69;19158 B12480.102;20521 B12480.71;21140 B12480.143;21322 B12480.73;27893 B12480.104;29448 B12480.75;31794 B12480.105;31953 B12480.77;27980 B12480.106;30035 B12480.79;33456 B12480.107;34132 B12480.81;35803 B12480.108;37677 B12480.83;39964 B12480.109;40137 B12480.85;32739 B12480.110;32988 B12480.87;33939 B12480.144;34242 B12480.89;39301 B12480.112;39652 B12480.91;40041 B12480.113;40232 B12480.93;41152 B12480.114;41293 B12480.95;41934 B12480.115;41993 B12480.97;42362 B12480.116;42427 B12480.99;42639 B12480.117;42759 B12480.101"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10544 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (157453) 67108864, degreeTerms% "10544 1;10548 -1;19612 -1;20576 -1;21140 -1;21322 -1;29019 -1;29534 -1;31794 -1;31953 -1;32656 -1;32914 -1;33456 -1;34132 -1;39214 -1;39552 -1;39964 -1;40137 -1;29354 -1;30110 -1;33939 -1;34242 -1;37619 -1;37725 -1;40041 -1;40232 -1;41211 -1;41376 -1;41934 -1;41993 -1;42489 -1;42546 -1;42639 -1;42759 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10548 B12480.69;19612 B12480.118;20576 B12480.72;21140 B12480.143;21322 B12480.73;29019 B12480.145;29534 B12480.76;31794 B12480.105;31953 B12480.77;32656 B12480.120;32914 B12480.80;33456 B12480.107;34132 B12480.81;39214 B12480.121;39552 B12480.84;39964 B12480.109;40137 B12480.85;29354 B12480.122;30110 B12480.88;33939 B12480.144;34242 B12480.89;37619 B12480.146;37725 B12480.92;40041 B12480.113;40232 B12480.93;41211 B12480.124;41376 B12480.96;41934 B12480.115;41993 B12480.97;42489 B12480.125;42546 B12480.100;42639 B12480.117;42759 B12480.101"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12592
end
end

/- ENReplay.Batches.Degree.B0197 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows12608

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10544 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-940819) 67108864, degreeTerms% "10544 1;10547 -1;25825 -1;27350 -1;27893 -1;29448 -1;29019 -1;29534 -1;31794 -1;31953 -1;33204 -1;37343 -1;35803 -1;37677 -1;39214 -1;39552 -1;39964 -1;40137 -1;37116 -1;37417 -1;39301 -1;39652 -1;37619 -1;37725 -1;40041 -1;40232 -1;42112 -1;42173 -1;42362 -1;42427 -1;42489 -1;42546 -1;42639 -1;42759 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10547 B12480.69;25825 B12480.126;27350 B12480.74;27893 B12480.104;29448 B12480.75;29019 B12480.145;29534 B12480.76;31794 B12480.105;31953 B12480.77;33204 B12480.127;37343 B12480.82;35803 B12480.108;37677 B12480.83;39214 B12480.121;39552 B12480.84;39964 B12480.109;40137 B12480.85;37116 B12480.128;37417 B12480.90;39301 B12480.112;39652 B12480.91;37619 B12480.146;37725 B12480.92;40041 B12480.113;40232 B12480.93;42112 B12480.129;42173 B12480.98;42362 B12480.116;42427 B12480.99;42489 B12480.125;42546 B12480.100;42639 B12480.117;42759 B12480.101"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10544 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (1133955) 67108864, degreeTerms% "10544 1;10546 -1;26602 -1;28603 -1;27980 -1;30035 -1;32656 -1;32914 -1;33456 -1;34132 -1;33204 -1;37343 -1;35803 -1;37677 -1;39214 -1;39552 -1;39964 -1;40137 -1;39131 -1;41018 -1;41152 -1;41293 -1;41211 -1;41376 -1;41934 -1;41993 -1;42112 -1;42173 -1;42362 -1;42427 -1;42489 -1;42546 -1;42639 -1;42759 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10546 B12480.69;26602 B12480.130;28603 B12480.78;27980 B12480.106;30035 B12480.79;32656 B12480.120;32914 B12480.80;33456 B12480.107;34132 B12480.81;33204 B12480.127;37343 B12480.82;35803 B12480.108;37677 B12480.83;39214 B12480.121;39552 B12480.84;39964 B12480.109;40137 B12480.85;39131 B12480.131;41018 B12480.94;41152 B12480.114;41293 B12480.95;41211 B12480.124;41376 B12480.96;41934 B12480.115;41993 B12480.97;42112 B12480.129;42173 B12480.98;42362 B12480.116;42427 B12480.99;42489 B12480.125;42546 B12480.100;42639 B12480.117;42759 B12480.101"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10544 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (327197) 33554432, degreeTerms% "10544 1;10545 -1;28163 -1;28814 -1;32739 -1;32988 -1;29354 -1;30110 -1;33939 -1;34242 -1;37116 -1;37417 -1;39301 -1;39652 -1;37619 -1;37725 -1;40041 -1;40232 -1;39131 -1;41018 -1;41152 -1;41293 -1;41211 -1;41376 -1;41934 -1;41993 -1;42112 -1;42173 -1;42362 -1;42427 -1;42489 -1;42546 -1;42639 -1;42759 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10545 B12480.69;28163 B12480.132;28814 B12480.86;32739 B12480.110;32988 B12480.87;29354 B12480.122;30110 B12480.88;33939 B12480.144;34242 B12480.89;37116 B12480.128;37417 B12480.90;39301 B12480.112;39652 B12480.91;37619 B12480.146;37725 B12480.92;40041 B12480.113;40232 B12480.93;39131 B12480.131;41018 B12480.94;41152 B12480.114;41293 B12480.95;41211 B12480.124;41376 B12480.96;41934 B12480.115;41993 B12480.97;42112 B12480.129;42173 B12480.98;42362 B12480.116;42427 B12480.99;42489 B12480.125;42546 B12480.100;42639 B12480.117;42759 B12480.101"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10551 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1359727) 67108864, degreeTerms% "10551 1;10557 -1;18759 -1;20522 -1;20580 -1;21323 -1;27349 -1;29449 -1;29538 -1;31954 -1;28604 -1;30037 -1;32915 -1;34134 -1;37342 -1;37658 -1;39553 -1;40138 -1;28819 -1;32992 -1;30115 -1;34248 -1;37419 -1;39656 -1;37728 -1;40236 -1;41020 -1;41294 -1;41381 -1;41994 -1;42174 -1;42428 -1;42549 -1;42760 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10557 B12480.69;18759 B12480.70;20522 B12480.71;20580 B12480.72;21323 B12480.73;27349 B12480.74;29449 B12480.75;29538 B12480.76;31954 B12480.77;28604 B12480.78;30037 B12480.79;32915 B12480.80;34134 B12480.81;37342 B12480.82;37658 B12480.136;39553 B12480.84;40138 B12480.85;28819 B12480.86;32992 B12480.87;30115 B12480.88;34248 B12480.89;37419 B12480.90;39656 B12480.91;37728 B12480.92;40236 B12480.93;41020 B12480.94;41294 B12480.95;41381 B12480.96;41994 B12480.97;42174 B12480.98;42428 B12480.99;42549 B12480.100;42760 B12480.101"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10551 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-372423) 33554432, degreeTerms% "10551 1;10556 -1;19166 -1;20522 -1;21145 -1;21323 -1;27884 -1;29449 -1;31795 -1;31954 -1;27989 -1;30037 -1;33475 -1;34134 -1;35780 -1;37658 -1;39965 -1;40138 -1;32744 -1;32992 -1;33966 -1;34248 -1;39305 -1;39656 -1;40046 -1;40236 -1;41153 -1;41294 -1;41935 -1;41994 -1;42363 -1;42428 -1;42640 -1;42760 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10556 B12480.69;19166 B12480.102;20522 B12480.71;21145 B12480.103;21323 B12480.73;27884 B12480.104;29449 B12480.75;31795 B12480.105;31954 B12480.77;27989 B12480.106;30037 B12480.79;33475 B12480.107;34134 B12480.81;35780 B12480.108;37658 B12480.136;39965 B12480.109;40138 B12480.85;32744 B12480.110;32992 B12480.87;33966 B12480.111;34248 B12480.89;39305 B12480.112;39656 B12480.91;40046 B12480.113;40236 B12480.93;41153 B12480.133;41294 B12480.95;41935 B12480.134;41994 B12480.97;42363 B12480.116;42428 B12480.99;42640 B12480.117;42760 B12480.101"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10551 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (22097) 67108864, degreeTerms% "10551 1;10555 -1;19655 -1;20580 -1;21145 -1;21323 -1;29032 -1;29538 -1;31795 -1;31954 -1;32657 -1;32915 -1;33475 -1;34134 -1;39215 -1;39553 -1;39965 -1;40138 -1;29406 -1;30115 -1;33966 -1;34248 -1;37634 -1;37728 -1;40046 -1;40236 -1;41216 -1;41381 -1;41935 -1;41994 -1;42492 -1;42549 -1;42640 -1;42760 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10555 B12480.69;19655 B12480.118;20580 B12480.72;21145 B12480.103;21323 B12480.73;29032 B12480.119;29538 B12480.76;31795 B12480.105;31954 B12480.77;32657 B12480.120;32915 B12480.80;33475 B12480.107;34134 B12480.81;39215 B12480.121;39553 B12480.84;39965 B12480.109;40138 B12480.85;29406 B12480.122;30115 B12480.88;33966 B12480.111;34248 B12480.89;37634 B12480.123;37728 B12480.92;40046 B12480.113;40236 B12480.93;41216 B12480.124;41381 B12480.96;41935 B12480.134;41994 B12480.97;42492 B12480.125;42549 B12480.100;42640 B12480.117;42760 B12480.101"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10551 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-674189) 67108864, degreeTerms% "10551 1;10554 -1;25797 -1;27349 -1;27884 -1;29449 -1;29032 -1;29538 -1;31795 -1;31954 -1;33165 -1;37342 -1;35780 -1;37658 -1;39215 -1;39553 -1;39965 -1;40138 -1;37112 -1;37419 -1;39305 -1;39656 -1;37634 -1;37728 -1;40046 -1;40236 -1;42093 -1;42174 -1;42363 -1;42428 -1;42492 -1;42549 -1;42640 -1;42760 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10554 B12480.69;25797 B12480.126;27349 B12480.74;27884 B12480.104;29449 B12480.75;29032 B12480.119;29538 B12480.76;31795 B12480.105;31954 B12480.77;33165 B12480.127;37342 B12480.82;35780 B12480.108;37658 B12480.136;39215 B12480.121;39553 B12480.84;39965 B12480.109;40138 B12480.85;37112 B12480.138;37419 B12480.90;39305 B12480.112;39656 B12480.91;37634 B12480.123;37728 B12480.92;40046 B12480.113;40236 B12480.93;42093 B12480.137;42174 B12480.98;42363 B12480.116;42428 B12480.99;42492 B12480.125;42549 B12480.100;42640 B12480.117;42760 B12480.101"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10551 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-243311) 33554432, degreeTerms% "10551 1;10553 -1;26601 -1;28604 -1;27989 -1;30037 -1;32657 -1;32915 -1;33475 -1;34134 -1;33165 -1;37342 -1;35780 -1;37658 -1;39215 -1;39553 -1;39965 -1;40138 -1;39129 -1;41020 -1;41153 -1;41294 -1;41216 -1;41381 -1;41935 -1;41994 -1;42093 -1;42174 -1;42363 -1;42428 -1;42492 -1;42549 -1;42640 -1;42760 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10553 B12480.69;26601 B12480.130;28604 B12480.78;27989 B12480.106;30037 B12480.79;32657 B12480.120;32915 B12480.80;33475 B12480.107;34134 B12480.81;33165 B12480.127;37342 B12480.82;35780 B12480.108;37658 B12480.136;39215 B12480.121;39553 B12480.84;39965 B12480.109;40138 B12480.85;39129 B12480.131;41020 B12480.94;41153 B12480.133;41294 B12480.95;41216 B12480.124;41381 B12480.96;41935 B12480.134;41994 B12480.97;42093 B12480.137;42174 B12480.98;42363 B12480.116;42428 B12480.99;42492 B12480.125;42549 B12480.100;42640 B12480.117;42760 B12480.101"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10551 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-75045) 33554432, degreeTerms% "10551 1;10552 -1;28168 -1;28819 -1;32744 -1;32992 -1;29406 -1;30115 -1;33966 -1;34248 -1;37112 -1;37419 -1;39305 -1;39656 -1;37634 -1;37728 -1;40046 -1;40236 -1;39129 -1;41020 -1;41153 -1;41294 -1;41216 -1;41381 -1;41935 -1;41994 -1;42093 -1;42174 -1;42363 -1;42428 -1;42492 -1;42549 -1;42640 -1;42760 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10552 B12480.69;28168 B12480.132;28819 B12480.86;32744 B12480.110;32992 B12480.87;29406 B12480.122;30115 B12480.88;33966 B12480.111;34248 B12480.89;37112 B12480.138;37419 B12480.90;39305 B12480.112;39656 B12480.91;37634 B12480.123;37728 B12480.92;40046 B12480.113;40236 B12480.93;39129 B12480.131;41020 B12480.94;41153 B12480.133;41294 B12480.95;41216 B12480.124;41381 B12480.96;41935 B12480.134;41994 B12480.97;42093 B12480.137;42174 B12480.98;42363 B12480.116;42428 B12480.99;42492 B12480.125;42549 B12480.100;42640 B12480.117;42760 B12480.101"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10558 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-150293) 16777216, degreeTerms% "10558 1;10564 -1;18760 -1;20523 -1;20581 -1;21324 -1;27351 -1;29451 -1;29539 -1;31955 -1;28605 -1;30038 -1;32916 -1;34135 -1;37344 -1;37678 -1;39554 -1;40139 -1;28817 -1;32991 -1;30114 -1;34247 -1;37420 -1;39657 -1;37729 -1;40237 -1;41019 -1;41295 -1;41380 -1;41995 -1;42175 -1;42429 -1;42550 -1;42761 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10564 B12480.69;18760 B12480.70;20523 B12480.71;20581 B12480.72;21324 B12480.73;27351 B12480.74;29451 B12480.75;29539 B12480.76;31955 B12480.77;28605 B12480.78;30038 B12480.79;32916 B12480.80;34135 B12480.81;37344 B12480.82;37678 B12480.83;39554 B12480.84;40139 B12480.85;28817 B12480.86;32991 B12480.87;30114 B12480.88;34247 B12480.89;37420 B12480.90;39657 B12480.91;37729 B12480.92;40237 B12480.93;41019 B12480.94;41295 B12480.95;41380 B12480.96;41995 B12480.97;42175 B12480.98;42429 B12480.99;42550 B12480.100;42761 B12480.101"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10558 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1909203) 67108864, degreeTerms% "10558 1;10563 -1;19173 -1;20523 -1;21153 -1;21324 -1;27908 -1;29451 -1;31797 -1;31955 -1;28004 -1;30038 -1;33483 -1;34135 -1;35795 -1;37678 -1;39966 -1;40139 -1;32742 -1;32991 -1;33965 -1;34247 -1;39306 -1;39657 -1;40047 -1;40237 -1;41153 -1;41295 -1;41935 -1;41995 -1;42364 -1;42429 -1;42641 -1;42761 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10563 B12480.69;19173 B12480.102;20523 B12480.71;21153 B12480.143;21324 B12480.73;27908 B12480.104;29451 B12480.75;31797 B12480.105;31955 B12480.77;28004 B12480.106;30038 B12480.79;33483 B12480.107;34135 B12480.81;35795 B12480.108;37678 B12480.83;39966 B12480.109;40139 B12480.85;32742 B12480.110;32991 B12480.87;33965 B12480.111;34247 B12480.89;39306 B12480.112;39657 B12480.91;40047 B12480.113;40237 B12480.93;41153 B12480.114;41295 B12480.95;41935 B12480.115;41995 B12480.97;42364 B12480.116;42429 B12480.99;42641 B12480.117;42761 B12480.101"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10558 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-487219) 67108864, degreeTerms% "10558 1;10562 -1;19656 -1;20581 -1;21153 -1;21324 -1;29033 -1;29539 -1;31797 -1;31955 -1;32658 -1;32916 -1;33483 -1;34135 -1;39216 -1;39554 -1;39966 -1;40139 -1;29404 -1;30114 -1;33965 -1;34247 -1;37635 -1;37729 -1;40047 -1;40237 -1;41215 -1;41380 -1;41935 -1;41995 -1;42493 -1;42550 -1;42641 -1;42761 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10562 B12480.69;19656 B12480.118;20581 B12480.72;21153 B12480.143;21324 B12480.73;29033 B12480.119;29539 B12480.76;31797 B12480.105;31955 B12480.77;32658 B12480.120;32916 B12480.80;33483 B12480.107;34135 B12480.81;39216 B12480.121;39554 B12480.84;39966 B12480.109;40139 B12480.85;29404 B12480.122;30114 B12480.88;33965 B12480.111;34247 B12480.89;37635 B12480.123;37729 B12480.92;40047 B12480.113;40237 B12480.93;41215 B12480.124;41380 B12480.96;41935 B12480.115;41995 B12480.97;42493 B12480.125;42550 B12480.100;42641 B12480.117;42761 B12480.101"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10558 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (87173) 33554432, degreeTerms% "10558 1;10561 -1;25826 -1;27351 -1;27908 -1;29451 -1;29033 -1;29539 -1;31797 -1;31955 -1;33203 -1;37344 -1;35795 -1;37678 -1;39216 -1;39554 -1;39966 -1;40139 -1;37119 -1;37420 -1;39306 -1;39657 -1;37635 -1;37729 -1;40047 -1;40237 -1;42113 -1;42175 -1;42364 -1;42429 -1;42493 -1;42550 -1;42641 -1;42761 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10561 B12480.69;25826 B12480.126;27351 B12480.74;27908 B12480.104;29451 B12480.75;29033 B12480.119;29539 B12480.76;31797 B12480.105;31955 B12480.77;33203 B12480.127;37344 B12480.82;35795 B12480.108;37678 B12480.83;39216 B12480.121;39554 B12480.84;39966 B12480.109;40139 B12480.85;37119 B12480.128;37420 B12480.90;39306 B12480.112;39657 B12480.91;37635 B12480.123;37729 B12480.92;40047 B12480.113;40237 B12480.93;42113 B12480.129;42175 B12480.98;42364 B12480.116;42429 B12480.99;42493 B12480.125;42550 B12480.100;42641 B12480.117;42761 B12480.101"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10558 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (142755) 33554432, degreeTerms% "10558 1;10560 -1;26603 -1;28605 -1;28004 -1;30038 -1;32658 -1;32916 -1;33483 -1;34135 -1;33203 -1;37344 -1;35795 -1;37678 -1;39216 -1;39554 -1;39966 -1;40139 -1;39126 -1;41019 -1;41153 -1;41295 -1;41215 -1;41380 -1;41935 -1;41995 -1;42113 -1;42175 -1;42364 -1;42429 -1;42493 -1;42550 -1;42641 -1;42761 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10560 B12480.69;26603 B12480.130;28605 B12480.78;28004 B12480.106;30038 B12480.79;32658 B12480.120;32916 B12480.80;33483 B12480.107;34135 B12480.81;33203 B12480.127;37344 B12480.82;35795 B12480.108;37678 B12480.83;39216 B12480.121;39554 B12480.84;39966 B12480.109;40139 B12480.85;39126 B12480.131;41019 B12480.94;41153 B12480.114;41295 B12480.95;41215 B12480.124;41380 B12480.96;41935 B12480.115;41995 B12480.97;42113 B12480.129;42175 B12480.98;42364 B12480.116;42429 B12480.99;42493 B12480.125;42550 B12480.100;42641 B12480.117;42761 B12480.101"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10558 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (305289) 67108864, degreeTerms% "10558 1;10559 -1;28166 -1;28817 -1;32742 -1;32991 -1;29404 -1;30114 -1;33965 -1;34247 -1;37119 -1;37420 -1;39306 -1;39657 -1;37635 -1;37729 -1;40047 -1;40237 -1;39126 -1;41019 -1;41153 -1;41295 -1;41215 -1;41380 -1;41935 -1;41995 -1;42113 -1;42175 -1;42364 -1;42429 -1;42493 -1;42550 -1;42641 -1;42761 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10559 B12480.69;28166 B12480.132;28817 B12480.86;32742 B12480.110;32991 B12480.87;29404 B12480.122;30114 B12480.88;33965 B12480.111;34247 B12480.89;37119 B12480.128;37420 B12480.90;39306 B12480.112;39657 B12480.91;37635 B12480.123;37729 B12480.92;40047 B12480.113;40237 B12480.93;39126 B12480.131;41019 B12480.94;41153 B12480.114;41295 B12480.95;41215 B12480.124;41380 B12480.96;41935 B12480.115;41995 B12480.97;42113 B12480.129;42175 B12480.98;42364 B12480.116;42429 B12480.99;42493 B12480.125;42550 B12480.100;42641 B12480.117;42761 B12480.101"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10565 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-137981) 4194304, degreeTerms% "10565 1;10571 -1;18761 -1;20524 -1;20577 -1;21325 -1;27350 -1;29452 -1;29535 -1;31956 -1;28608 -1;30040 -1;32919 -1;34138 -1;37345 -1;37681 -1;39556 -1;40143 -1;28815 -1;32989 -1;30112 -1;34244 -1;37417 -1;39653 -1;37726 -1;40233 -1;41022 -1;41299 -1;41379 -1;42000 -1;42176 -1;42430 -1;42547 -1;42762 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10571 B12480.69;18761 B12480.70;20524 B12480.71;20577 B12480.72;21325 B12480.73;27350 B12480.139;29452 B12480.75;29535 B12480.76;31956 B12480.77;28608 B12480.78;30040 B12480.79;32919 B12480.80;34138 B12480.81;37345 B12480.82;37681 B12480.83;39556 B12480.84;40143 B12480.85;28815 B12480.86;32989 B12480.87;30112 B12480.88;34244 B12480.89;37417 B12480.140;39653 B12480.91;37726 B12480.92;40233 B12480.93;41022 B12480.94;41299 B12480.95;41379 B12480.96;42000 B12480.97;42176 B12480.98;42430 B12480.99;42547 B12480.100;42762 B12480.101"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows12608
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12624

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10565 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-695063) 16777216, degreeTerms% "10565 1;10570 -1;19190 -1;20524 -1;21159 -1;21325 -1;27921 -1;29452 -1;31798 -1;31956 -1;28015 -1;30040 -1;33495 -1;34138 -1;35814 -1;37681 -1;39968 -1;40143 -1;32740 -1;32989 -1;33957 -1;34244 -1;39302 -1;39653 -1;40043 -1;40233 -1;41155 -1;41299 -1;41938 -1;42000 -1;42365 -1;42430 -1;42642 -1;42762 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10570 B12480.69;19190 B12480.102;20524 B12480.71;21159 B12480.143;21325 B12480.73;27921 B12480.104;29452 B12480.75;31798 B12480.105;31956 B12480.77;28015 B12480.106;30040 B12480.79;33495 B12480.107;34138 B12480.81;35814 B12480.108;37681 B12480.83;39968 B12480.109;40143 B12480.85;32740 B12480.110;32989 B12480.87;33957 B12480.144;34244 B12480.89;39302 B12480.112;39653 B12480.91;40043 B12480.113;40233 B12480.93;41155 B12480.114;41299 B12480.95;41938 B12480.115;42000 B12480.97;42365 B12480.116;42430 B12480.99;42642 B12480.117;42762 B12480.101"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10565 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1747007) 33554432, degreeTerms% "10565 1;10569 -1;19621 -1;20577 -1;21159 -1;21325 -1;29010 -1;29535 -1;31798 -1;31956 -1;32661 -1;32919 -1;33495 -1;34138 -1;39218 -1;39556 -1;39968 -1;40143 -1;29364 -1;30112 -1;33957 -1;34244 -1;37609 -1;37726 -1;40043 -1;40233 -1;41214 -1;41379 -1;41938 -1;42000 -1;42490 -1;42547 -1;42642 -1;42762 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10569 B12480.69;19621 B12480.118;20577 B12480.72;21159 B12480.143;21325 B12480.73;29010 B12480.145;29535 B12480.76;31798 B12480.105;31956 B12480.77;32661 B12480.120;32919 B12480.80;33495 B12480.107;34138 B12480.81;39218 B12480.121;39556 B12480.84;39968 B12480.109;40143 B12480.85;29364 B12480.122;30112 B12480.88;33957 B12480.144;34244 B12480.89;37609 B12480.146;37726 B12480.92;40043 B12480.113;40233 B12480.93;41214 B12480.124;41379 B12480.96;41938 B12480.115;42000 B12480.97;42490 B12480.125;42547 B12480.100;42642 B12480.117;42762 B12480.101"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10565 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (128745) 33554432, degreeTerms% "10565 1;10568 -1;25805 -1;27350 -1;27921 -1;29452 -1;29010 -1;29535 -1;31798 -1;31956 -1;33184 -1;37345 -1;35814 -1;37681 -1;39218 -1;39556 -1;39968 -1;40143 -1;37104 -1;37417 -1;39302 -1;39653 -1;37609 -1;37726 -1;40043 -1;40233 -1;42114 -1;42176 -1;42365 -1;42430 -1;42490 -1;42547 -1;42642 -1;42762 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10568 B12480.69;25805 B12480.126;27350 B12480.139;27921 B12480.104;29452 B12480.75;29010 B12480.145;29535 B12480.76;31798 B12480.105;31956 B12480.77;33184 B12480.127;37345 B12480.82;35814 B12480.108;37681 B12480.83;39218 B12480.121;39556 B12480.84;39968 B12480.109;40143 B12480.85;37104 B12480.138;37417 B12480.140;39302 B12480.112;39653 B12480.91;37609 B12480.146;37726 B12480.92;40043 B12480.113;40233 B12480.93;42114 B12480.129;42176 B12480.98;42365 B12480.116;42430 B12480.99;42490 B12480.125;42547 B12480.100;42642 B12480.117;42762 B12480.101"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10565 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-34415) 33554432, degreeTerms% "10565 1;10567 -1;26606 -1;28608 -1;28015 -1;30040 -1;32661 -1;32919 -1;33495 -1;34138 -1;33184 -1;37345 -1;35814 -1;37681 -1;39218 -1;39556 -1;39968 -1;40143 -1;39133 -1;41022 -1;41155 -1;41299 -1;41214 -1;41379 -1;41938 -1;42000 -1;42114 -1;42176 -1;42365 -1;42430 -1;42490 -1;42547 -1;42642 -1;42762 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10567 B12480.69;26606 B12480.130;28608 B12480.78;28015 B12480.106;30040 B12480.79;32661 B12480.120;32919 B12480.80;33495 B12480.107;34138 B12480.81;33184 B12480.127;37345 B12480.82;35814 B12480.108;37681 B12480.83;39218 B12480.121;39556 B12480.84;39968 B12480.109;40143 B12480.85;39133 B12480.131;41022 B12480.94;41155 B12480.114;41299 B12480.95;41214 B12480.124;41379 B12480.96;41938 B12480.115;42000 B12480.97;42114 B12480.129;42176 B12480.98;42365 B12480.116;42430 B12480.99;42490 B12480.125;42547 B12480.100;42642 B12480.117;42762 B12480.101"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10565 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-3263629) 67108864, degreeTerms% "10565 1;10566 -1;28164 -1;28815 -1;32740 -1;32989 -1;29364 -1;30112 -1;33957 -1;34244 -1;37104 -1;37417 -1;39302 -1;39653 -1;37609 -1;37726 -1;40043 -1;40233 -1;39133 -1;41022 -1;41155 -1;41299 -1;41214 -1;41379 -1;41938 -1;42000 -1;42114 -1;42176 -1;42365 -1;42430 -1;42490 -1;42547 -1;42642 -1;42762 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10566 B12480.69;28164 B12480.132;28815 B12480.86;32740 B12480.110;32989 B12480.87;29364 B12480.122;30112 B12480.88;33957 B12480.144;34244 B12480.89;37104 B12480.138;37417 B12480.140;39302 B12480.112;39653 B12480.91;37609 B12480.146;37726 B12480.92;40043 B12480.113;40233 B12480.93;39133 B12480.131;41022 B12480.94;41155 B12480.114;41299 B12480.95;41214 B12480.124;41379 B12480.96;41938 B12480.115;42000 B12480.97;42114 B12480.129;42176 B12480.98;42365 B12480.116;42430 B12480.99;42490 B12480.125;42547 B12480.100;42642 B12480.117;42762 B12480.101"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10572 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-825281) 16777216, degreeTerms% "10572 1;10578 -1;18762 -1;20525 -1;20578 -1;21326 -1;27352 -1;29453 -1;29537 -1;31957 -1;28606 -1;30039 -1;32917 -1;34137 -1;37347 -1;37682 -1;39557 -1;40144 -1;28816 -1;32990 -1;30113 -1;34245 -1;37418 -1;39654 -1;37727 -1;40234 -1;41021 -1;41298 -1;41378 -1;41999 -1;42177 -1;42431 -1;42548 -1;42763 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10578 B12480.69;18762 B12480.70;20525 B12480.71;20578 B12480.72;21326 B12480.73;27352 B12480.74;29453 B12480.75;29537 B12480.76;31957 B12480.77;28606 B12480.78;30039 B12480.79;32917 B12480.80;34137 B12480.81;37347 B12480.82;37682 B12480.83;39557 B12480.84;40144 B12480.85;28816 B12480.86;32990 B12480.87;30113 B12480.88;34245 B12480.89;37418 B12480.90;39654 B12480.91;37727 B12480.92;40234 B12480.93;41021 B12480.94;41298 B12480.95;41378 B12480.96;41999 B12480.97;42177 B12480.98;42431 B12480.99;42548 B12480.100;42763 B12480.101"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10572 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1923173) 33554432, degreeTerms% "10572 1;10577 -1;19191 -1;20525 -1;21163 -1;21326 -1;27923 -1;29453 -1;31800 -1;31957 -1;28013 -1;30039 -1;33493 -1;34137 -1;35819 -1;37682 -1;39969 -1;40144 -1;32741 -1;32990 -1;33963 -1;34245 -1;39303 -1;39654 -1;40044 -1;40234 -1;41154 -1;41298 -1;41937 -1;41999 -1;42366 -1;42431 -1;42643 -1;42763 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10577 B12480.69;19191 B12480.102;20525 B12480.71;21163 B12480.103;21326 B12480.73;27923 B12480.104;29453 B12480.75;31800 B12480.105;31957 B12480.77;28013 B12480.106;30039 B12480.79;33493 B12480.107;34137 B12480.81;35819 B12480.108;37682 B12480.83;39969 B12480.109;40144 B12480.85;32741 B12480.110;32990 B12480.87;33963 B12480.111;34245 B12480.89;39303 B12480.112;39654 B12480.91;40044 B12480.113;40234 B12480.93;41154 B12480.114;41298 B12480.95;41937 B12480.115;41999 B12480.97;42366 B12480.116;42431 B12480.99;42643 B12480.117;42763 B12480.101"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10572 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2019017) 67108864, degreeTerms% "10572 1;10576 -1;19629 -1;20578 -1;21163 -1;21326 -1;29031 -1;29537 -1;31800 -1;31957 -1;32659 -1;32917 -1;33493 -1;34137 -1;39219 -1;39557 -1;39969 -1;40144 -1;29381 -1;30113 -1;33963 -1;34245 -1;37633 -1;37727 -1;40044 -1;40234 -1;41213 -1;41378 -1;41937 -1;41999 -1;42491 -1;42548 -1;42643 -1;42763 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10576 B12480.69;19629 B12480.118;20578 B12480.72;21163 B12480.103;21326 B12480.73;29031 B12480.119;29537 B12480.76;31800 B12480.105;31957 B12480.77;32659 B12480.120;32917 B12480.80;33493 B12480.107;34137 B12480.81;39219 B12480.121;39557 B12480.84;39969 B12480.109;40144 B12480.85;29381 B12480.122;30113 B12480.88;33963 B12480.111;34245 B12480.89;37633 B12480.123;37727 B12480.92;40044 B12480.113;40234 B12480.93;41213 B12480.124;41378 B12480.96;41937 B12480.115;41999 B12480.97;42491 B12480.125;42548 B12480.100;42643 B12480.117;42763 B12480.101"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10572 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (16067) 67108864, degreeTerms% "10572 1;10575 -1;25827 -1;27352 -1;27923 -1;29453 -1;29031 -1;29537 -1;31800 -1;31957 -1;33200 -1;37347 -1;35819 -1;37682 -1;39219 -1;39557 -1;39969 -1;40144 -1;37117 -1;37418 -1;39303 -1;39654 -1;37633 -1;37727 -1;40044 -1;40234 -1;42115 -1;42177 -1;42366 -1;42431 -1;42491 -1;42548 -1;42643 -1;42763 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10575 B12480.69;25827 B12480.126;27352 B12480.74;27923 B12480.104;29453 B12480.75;29031 B12480.119;29537 B12480.76;31800 B12480.105;31957 B12480.77;33200 B12480.127;37347 B12480.82;35819 B12480.108;37682 B12480.83;39219 B12480.121;39557 B12480.84;39969 B12480.109;40144 B12480.85;37117 B12480.128;37418 B12480.90;39303 B12480.112;39654 B12480.91;37633 B12480.123;37727 B12480.92;40044 B12480.113;40234 B12480.93;42115 B12480.129;42177 B12480.98;42366 B12480.116;42431 B12480.99;42491 B12480.125;42548 B12480.100;42643 B12480.117;42763 B12480.101"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10572 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-87375) 33554432, degreeTerms% "10572 1;10574 -1;26598 -1;28606 -1;28013 -1;30039 -1;32659 -1;32917 -1;33493 -1;34137 -1;33200 -1;37347 -1;35819 -1;37682 -1;39219 -1;39557 -1;39969 -1;40144 -1;39124 -1;41021 -1;41154 -1;41298 -1;41213 -1;41378 -1;41937 -1;41999 -1;42115 -1;42177 -1;42366 -1;42431 -1;42491 -1;42548 -1;42643 -1;42763 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10574 B12480.69;26598 B12480.130;28606 B12480.78;28013 B12480.106;30039 B12480.79;32659 B12480.120;32917 B12480.80;33493 B12480.107;34137 B12480.81;33200 B12480.127;37347 B12480.82;35819 B12480.108;37682 B12480.83;39219 B12480.121;39557 B12480.84;39969 B12480.109;40144 B12480.85;39124 B12480.131;41021 B12480.94;41154 B12480.114;41298 B12480.95;41213 B12480.124;41378 B12480.96;41937 B12480.115;41999 B12480.97;42115 B12480.129;42177 B12480.98;42366 B12480.116;42431 B12480.99;42491 B12480.125;42548 B12480.100;42643 B12480.117;42763 B12480.101"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10572 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1140875) 67108864, degreeTerms% "10572 1;10573 -1;28165 -1;28816 -1;32741 -1;32990 -1;29381 -1;30113 -1;33963 -1;34245 -1;37117 -1;37418 -1;39303 -1;39654 -1;37633 -1;37727 -1;40044 -1;40234 -1;39124 -1;41021 -1;41154 -1;41298 -1;41213 -1;41378 -1;41937 -1;41999 -1;42115 -1;42177 -1;42366 -1;42431 -1;42491 -1;42548 -1;42643 -1;42763 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10573 B12480.69;28165 B12480.132;28816 B12480.86;32741 B12480.110;32990 B12480.87;29381 B12480.122;30113 B12480.88;33963 B12480.111;34245 B12480.89;37117 B12480.128;37418 B12480.90;39303 B12480.112;39654 B12480.91;37633 B12480.123;37727 B12480.92;40044 B12480.113;40234 B12480.93;39124 B12480.131;41021 B12480.94;41154 B12480.114;41298 B12480.95;41213 B12480.124;41378 B12480.96;41937 B12480.115;41999 B12480.97;42115 B12480.129;42177 B12480.98;42366 B12480.116;42431 B12480.99;42491 B12480.125;42548 B12480.100;42643 B12480.117;42763 B12480.101"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10579 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-646817) 33554432, degreeTerms% "10579 1;10585 -1;18763 -1;20526 -1;20567 -1;21327 -1;27353 -1;29455 -1;29524 -1;31959 -1;28626 -1;30058 -1;32929 -1;34150 -1;37358 -1;37683 -1;39560 -1;40145 -1;28775 -1;32968 -1;30079 -1;34220 -1;37406 -1;39641 -1;37717 -1;40223 -1;41025 -1;41310 -1;41368 -1;42001 -1;42178 -1;42432 -1;42535 -1;42764 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10585 B12480.69;18763 B12480.70;20526 B12480.71;20567 B12480.72;21327 B12480.73;27353 B12480.139;29455 B12480.75;29524 B12480.76;31959 B12480.77;28626 B12480.78;30058 B12480.79;32929 B12480.80;34150 B12480.81;37358 B12480.82;37683 B12480.83;39560 B12480.84;40145 B12480.85;28775 B12480.86;32968 B12480.87;30079 B12480.88;34220 B12480.89;37406 B12480.140;39641 B12480.91;37717 B12480.92;40223 B12480.93;41025 B12480.94;41310 B12480.95;41368 B12480.96;42001 B12480.97;42178 B12480.98;42432 B12480.99;42535 B12480.100;42764 B12480.101"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10579 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-685913) 67108864, degreeTerms% "10579 1;10584 -1;19192 -1;20526 -1;21165 -1;21327 -1;27924 -1;29455 -1;31802 -1;31959 -1;28021 -1;30058 -1;33503 -1;34150 -1;35824 -1;37683 -1;39970 -1;40145 -1;32719 -1;32968 -1;33944 -1;34220 -1;39290 -1;39641 -1;40029 -1;40223 -1;41156 -1;41310 -1;41939 -1;42001 -1;42367 -1;42432 -1;42644 -1;42764 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10584 B12480.69;19192 B12480.102;20526 B12480.71;21165 B12480.103;21327 B12480.73;27924 B12480.104;29455 B12480.75;31802 B12480.105;31959 B12480.77;28021 B12480.106;30058 B12480.79;33503 B12480.107;34150 B12480.81;35824 B12480.108;37683 B12480.83;39970 B12480.109;40145 B12480.85;32719 B12480.110;32968 B12480.87;33944 B12480.111;34220 B12480.89;39290 B12480.112;39641 B12480.91;40029 B12480.113;40223 B12480.93;41156 B12480.114;41310 B12480.95;41939 B12480.115;42001 B12480.97;42367 B12480.116;42432 B12480.99;42644 B12480.117;42764 B12480.101"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10579 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-2277477) 67108864, degreeTerms% "10579 1;10583 -1;19650 -1;20567 -1;21165 -1;21327 -1;29023 -1;29524 -1;31802 -1;31959 -1;32672 -1;32929 -1;33503 -1;34150 -1;39222 -1;39560 -1;39970 -1;40145 -1;29385 -1;30079 -1;33944 -1;34220 -1;37624 -1;37717 -1;40029 -1;40223 -1;41198 -1;41368 -1;41939 -1;42001 -1;42478 -1;42535 -1;42644 -1;42764 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10583 B12480.69;19650 B12480.118;20567 B12480.72;21165 B12480.103;21327 B12480.73;29023 B12480.119;29524 B12480.76;31802 B12480.105;31959 B12480.77;32672 B12480.120;32929 B12480.80;33503 B12480.107;34150 B12480.81;39222 B12480.121;39560 B12480.84;39970 B12480.109;40145 B12480.85;29385 B12480.122;30079 B12480.88;33944 B12480.111;34220 B12480.89;37624 B12480.123;37717 B12480.92;40029 B12480.113;40223 B12480.93;41198 B12480.124;41368 B12480.96;41939 B12480.115;42001 B12480.97;42478 B12480.125;42535 B12480.100;42644 B12480.117;42764 B12480.101"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10579 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-403677) 16777216, degreeTerms% "10579 1;10582 -1;25828 -1;27353 -1;27924 -1;29455 -1;29023 -1;29524 -1;31802 -1;31959 -1;33226 -1;37358 -1;35824 -1;37683 -1;39222 -1;39560 -1;39970 -1;40145 -1;37097 -1;37406 -1;39290 -1;39641 -1;37624 -1;37717 -1;40029 -1;40223 -1;42116 -1;42178 -1;42367 -1;42432 -1;42478 -1;42535 -1;42644 -1;42764 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10582 B12480.69;25828 B12480.126;27353 B12480.139;27924 B12480.104;29455 B12480.75;29023 B12480.119;29524 B12480.76;31802 B12480.105;31959 B12480.77;33226 B12480.127;37358 B12480.82;35824 B12480.108;37683 B12480.83;39222 B12480.121;39560 B12480.84;39970 B12480.109;40145 B12480.85;37097 B12480.128;37406 B12480.140;39290 B12480.112;39641 B12480.91;37624 B12480.123;37717 B12480.92;40029 B12480.113;40223 B12480.93;42116 B12480.129;42178 B12480.98;42367 B12480.116;42432 B12480.99;42478 B12480.125;42535 B12480.100;42644 B12480.117;42764 B12480.101"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10579 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-85483) 8388608, degreeTerms% "10579 1;10581 -1;26649 -1;28626 -1;28021 -1;30058 -1;32672 -1;32929 -1;33503 -1;34150 -1;33226 -1;37358 -1;35824 -1;37683 -1;39222 -1;39560 -1;39970 -1;40145 -1;39161 -1;41025 -1;41156 -1;41310 -1;41198 -1;41368 -1;41939 -1;42001 -1;42116 -1;42178 -1;42367 -1;42432 -1;42478 -1;42535 -1;42644 -1;42764 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10581 B12480.69;26649 B12480.130;28626 B12480.78;28021 B12480.106;30058 B12480.79;32672 B12480.120;32929 B12480.80;33503 B12480.107;34150 B12480.81;33226 B12480.127;37358 B12480.82;35824 B12480.108;37683 B12480.83;39222 B12480.121;39560 B12480.84;39970 B12480.109;40145 B12480.85;39161 B12480.131;41025 B12480.94;41156 B12480.114;41310 B12480.95;41198 B12480.124;41368 B12480.96;41939 B12480.115;42001 B12480.97;42116 B12480.129;42178 B12480.98;42367 B12480.116;42432 B12480.99;42478 B12480.125;42535 B12480.100;42644 B12480.117;42764 B12480.101"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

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

end EN.Certificate.ReplayDegreeRows.Rows12624
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12640

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10579 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1874959) 67108864, degreeTerms% "10579 1;10580 -1;28135 -1;28775 -1;32719 -1;32968 -1;29385 -1;30079 -1;33944 -1;34220 -1;37097 -1;37406 -1;39290 -1;39641 -1;37624 -1;37717 -1;40029 -1;40223 -1;39161 -1;41025 -1;41156 -1;41310 -1;41198 -1;41368 -1;41939 -1;42001 -1;42116 -1;42178 -1;42367 -1;42432 -1;42478 -1;42535 -1;42644 -1;42764 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10580 B12480.69;28135 B12480.132;28775 B12480.86;32719 B12480.110;32968 B12480.87;29385 B12480.122;30079 B12480.88;33944 B12480.111;34220 B12480.89;37097 B12480.128;37406 B12480.140;39290 B12480.112;39641 B12480.91;37624 B12480.123;37717 B12480.92;40029 B12480.113;40223 B12480.93;39161 B12480.131;41025 B12480.94;41156 B12480.114;41310 B12480.95;41198 B12480.124;41368 B12480.96;41939 B12480.115;42001 B12480.97;42116 B12480.129;42178 B12480.98;42367 B12480.116;42432 B12480.99;42478 B12480.125;42535 B12480.100;42644 B12480.117;42764 B12480.101"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10586 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-797787) 67108864, degreeTerms% "10586 1;10592 -1;18765 -1;20528 -1;20569 -1;21328 -1;27358 -1;29456 -1;29526 -1;31960 -1;28627 -1;30038 -1;32930 -1;34151 -1;37360 -1;37678 -1;39561 -1;40147 -1;28780 -1;32972 -1;30083 -1;34223 -1;37410 -1;39643 -1;37719 -1;40225 -1;41027 -1;41312 -1;41370 -1;42003 -1;42182 -1;42434 -1;42539 -1;42765 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10592 B12480.69;18765 B12480.70;20528 B12480.71;20569 B12480.72;21328 B12480.73;27358 B12480.139;29456 B12480.75;29526 B12480.76;31960 B12480.77;28627 B12480.78;30038 B12480.135;32930 B12480.80;34151 B12480.81;37360 B12480.82;37678 B12480.136;39561 B12480.84;40147 B12480.85;28780 B12480.86;32972 B12480.87;30083 B12480.88;34223 B12480.89;37410 B12480.140;39643 B12480.91;37719 B12480.92;40225 B12480.93;41027 B12480.94;41312 B12480.95;41370 B12480.96;42003 B12480.97;42182 B12480.98;42434 B12480.99;42539 B12480.100;42765 B12480.101"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10586 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (53815) 67108864, degreeTerms% "10586 1;10591 -1;19159 -1;20528 -1;21141 -1;21328 -1;27894 -1;29456 -1;31803 -1;31960 -1;27982 -1;30038 -1;33458 -1;34151 -1;35806 -1;37678 -1;39971 -1;40147 -1;32722 -1;32972 -1;33937 -1;34223 -1;39292 -1;39643 -1;40031 -1;40225 -1;41158 -1;41312 -1;41941 -1;42003 -1;42369 -1;42434 -1;42645 -1;42765 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10591 B12480.69;19159 B12480.102;20528 B12480.71;21141 B12480.143;21328 B12480.73;27894 B12480.104;29456 B12480.75;31803 B12480.105;31960 B12480.77;27982 B12480.106;30038 B12480.135;33458 B12480.107;34151 B12480.81;35806 B12480.108;37678 B12480.136;39971 B12480.109;40147 B12480.85;32722 B12480.110;32972 B12480.87;33937 B12480.144;34223 B12480.89;39292 B12480.112;39643 B12480.91;40031 B12480.113;40225 B12480.93;41158 B12480.114;41312 B12480.95;41941 B12480.115;42003 B12480.97;42369 B12480.116;42434 B12480.99;42645 B12480.117;42765 B12480.101"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10586 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (1400661) 67108864, degreeTerms% "10586 1;10590 -1;19611 -1;20569 -1;21141 -1;21328 -1;29018 -1;29526 -1;31803 -1;31960 -1;32673 -1;32930 -1;33458 -1;34151 -1;39223 -1;39561 -1;39971 -1;40147 -1;29351 -1;30083 -1;33937 -1;34223 -1;37618 -1;37719 -1;40031 -1;40225 -1;41201 -1;41370 -1;41941 -1;42003 -1;42482 -1;42539 -1;42645 -1;42765 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10590 B12480.69;19611 B12480.118;20569 B12480.72;21141 B12480.143;21328 B12480.73;29018 B12480.145;29526 B12480.76;31803 B12480.105;31960 B12480.77;32673 B12480.120;32930 B12480.80;33458 B12480.107;34151 B12480.81;39223 B12480.121;39561 B12480.84;39971 B12480.109;40147 B12480.85;29351 B12480.122;30083 B12480.88;33937 B12480.144;34223 B12480.89;37618 B12480.146;37719 B12480.92;40031 B12480.113;40225 B12480.93;41201 B12480.124;41370 B12480.96;41941 B12480.115;42003 B12480.97;42482 B12480.125;42539 B12480.100;42645 B12480.117;42765 B12480.101"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10586 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-73659) 8388608, degreeTerms% "10586 1;10589 -1;25829 -1;27358 -1;27894 -1;29456 -1;29018 -1;29526 -1;31803 -1;31960 -1;33225 -1;37360 -1;35806 -1;37678 -1;39223 -1;39561 -1;39971 -1;40147 -1;37101 -1;37410 -1;39292 -1;39643 -1;37618 -1;37719 -1;40031 -1;40225 -1;42119 -1;42182 -1;42369 -1;42434 -1;42482 -1;42539 -1;42645 -1;42765 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10589 B12480.69;25829 B12480.126;27358 B12480.139;27894 B12480.104;29456 B12480.75;29018 B12480.145;29526 B12480.76;31803 B12480.105;31960 B12480.77;33225 B12480.127;37360 B12480.82;35806 B12480.108;37678 B12480.136;39223 B12480.121;39561 B12480.84;39971 B12480.109;40147 B12480.85;37101 B12480.128;37410 B12480.140;39292 B12480.112;39643 B12480.91;37618 B12480.146;37719 B12480.92;40031 B12480.113;40225 B12480.93;42119 B12480.129;42182 B12480.98;42369 B12480.116;42434 B12480.99;42482 B12480.125;42539 B12480.100;42645 B12480.117;42765 B12480.101"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10586 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (721585) 67108864, degreeTerms% "10586 1;10588 -1;26640 -1;28627 -1;27982 -1;30038 -1;32673 -1;32930 -1;33458 -1;34151 -1;33225 -1;37360 -1;35806 -1;37678 -1;39223 -1;39561 -1;39971 -1;40147 -1;39165 -1;41027 -1;41158 -1;41312 -1;41201 -1;41370 -1;41941 -1;42003 -1;42119 -1;42182 -1;42369 -1;42434 -1;42482 -1;42539 -1;42645 -1;42765 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10588 B12480.69;26640 B12480.130;28627 B12480.78;27982 B12480.106;30038 B12480.135;32673 B12480.120;32930 B12480.80;33458 B12480.107;34151 B12480.81;33225 B12480.127;37360 B12480.82;35806 B12480.108;37678 B12480.136;39223 B12480.121;39561 B12480.84;39971 B12480.109;40147 B12480.85;39165 B12480.131;41027 B12480.94;41158 B12480.114;41312 B12480.95;41201 B12480.124;41370 B12480.96;41941 B12480.115;42003 B12480.97;42119 B12480.129;42182 B12480.98;42369 B12480.116;42434 B12480.99;42482 B12480.125;42539 B12480.100;42645 B12480.117;42765 B12480.101"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10586 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (402333) 67108864, degreeTerms% "10586 1;10587 -1;28139 -1;28780 -1;32722 -1;32972 -1;29351 -1;30083 -1;33937 -1;34223 -1;37101 -1;37410 -1;39292 -1;39643 -1;37618 -1;37719 -1;40031 -1;40225 -1;39165 -1;41027 -1;41158 -1;41312 -1;41201 -1;41370 -1;41941 -1;42003 -1;42119 -1;42182 -1;42369 -1;42434 -1;42482 -1;42539 -1;42645 -1;42765 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10587 B12480.69;28139 B12480.132;28780 B12480.86;32722 B12480.110;32972 B12480.87;29351 B12480.122;30083 B12480.88;33937 B12480.144;34223 B12480.89;37101 B12480.128;37410 B12480.140;39292 B12480.112;39643 B12480.91;37618 B12480.146;37719 B12480.92;40031 B12480.113;40225 B12480.93;39165 B12480.131;41027 B12480.94;41158 B12480.114;41312 B12480.95;41201 B12480.124;41370 B12480.96;41941 B12480.115;42003 B12480.97;42119 B12480.129;42182 B12480.98;42369 B12480.116;42434 B12480.99;42482 B12480.125;42539 B12480.100;42645 B12480.117;42765 B12480.101"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10593 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (38875) 4194304, degreeTerms% "10593 1;10599 -1;18766 -1;20529 -1;20572 -1;21329 -1;27355 -1;29457 -1;29530 -1;31961 -1;28628 -1;30047 -1;32931 -1;34153 -1;37359 -1;37660 -1;39562 -1;40148 -1;28785 -1;32977 -1;30088 -1;34229 -1;37412 -1;39647 -1;37722 -1;40229 -1;41029 -1;41313 -1;41373 -1;42004 -1;42183 -1;42435 -1;42542 -1;42766 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10599 B12480.69;18766 B12480.70;20529 B12480.71;20572 B12480.72;21329 B12480.73;27355 B12480.139;29457 B12480.75;29530 B12480.76;31961 B12480.77;28628 B12480.78;30047 B12480.135;32931 B12480.80;34153 B12480.81;37359 B12480.82;37660 B12480.136;39562 B12480.84;40148 B12480.85;28785 B12480.86;32977 B12480.87;30088 B12480.88;34229 B12480.89;37412 B12480.140;39647 B12480.91;37722 B12480.92;40229 B12480.93;41029 B12480.94;41313 B12480.95;41373 B12480.96;42004 B12480.97;42183 B12480.98;42435 B12480.99;42542 B12480.100;42766 B12480.101"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10593 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-926149) 67108864, degreeTerms% "10593 1;10598 -1;19167 -1;20529 -1;21146 -1;21329 -1;27885 -1;29457 -1;31804 -1;31961 -1;27991 -1;30047 -1;33477 -1;34153 -1;35782 -1;37660 -1;39972 -1;40148 -1;32727 -1;32977 -1;33952 -1;34229 -1;39296 -1;39647 -1;40036 -1;40229 -1;41161 -1;41313 -1;41944 -1;42004 -1;42370 -1;42435 -1;42646 -1;42766 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10598 B12480.69;19167 B12480.102;20529 B12480.71;21146 B12480.103;21329 B12480.73;27885 B12480.104;29457 B12480.75;31804 B12480.105;31961 B12480.77;27991 B12480.106;30047 B12480.135;33477 B12480.107;34153 B12480.81;35782 B12480.108;37660 B12480.136;39972 B12480.109;40148 B12480.85;32727 B12480.110;32977 B12480.87;33952 B12480.111;34229 B12480.89;39296 B12480.112;39647 B12480.91;40036 B12480.113;40229 B12480.93;41161 B12480.114;41313 B12480.95;41944 B12480.115;42004 B12480.97;42370 B12480.116;42435 B12480.99;42646 B12480.117;42766 B12480.101"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10593 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (329791) 16777216, degreeTerms% "10593 1;10597 -1;19652 -1;20572 -1;21146 -1;21329 -1;29027 -1;29530 -1;31804 -1;31961 -1;32674 -1;32931 -1;33477 -1;34153 -1;39224 -1;39562 -1;39972 -1;40148 -1;29391 -1;30088 -1;33952 -1;34229 -1;37628 -1;37722 -1;40036 -1;40229 -1;41206 -1;41373 -1;41944 -1;42004 -1;42485 -1;42542 -1;42646 -1;42766 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10597 B12480.69;19652 B12480.118;20572 B12480.72;21146 B12480.103;21329 B12480.73;29027 B12480.119;29530 B12480.76;31804 B12480.105;31961 B12480.77;32674 B12480.120;32931 B12480.80;33477 B12480.107;34153 B12480.81;39224 B12480.121;39562 B12480.84;39972 B12480.109;40148 B12480.85;29391 B12480.122;30088 B12480.88;33952 B12480.111;34229 B12480.89;37628 B12480.123;37722 B12480.92;40036 B12480.113;40229 B12480.93;41206 B12480.124;41373 B12480.96;41944 B12480.115;42004 B12480.97;42485 B12480.125;42542 B12480.100;42646 B12480.117;42766 B12480.101"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10593 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (158491) 16777216, degreeTerms% "10593 1;10596 -1;25798 -1;27355 -1;27885 -1;29457 -1;29027 -1;29530 -1;31804 -1;31961 -1;33171 -1;37359 -1;35782 -1;37660 -1;39224 -1;39562 -1;39972 -1;40148 -1;37103 -1;37412 -1;39296 -1;39647 -1;37628 -1;37722 -1;40036 -1;40229 -1;42099 -1;42183 -1;42370 -1;42435 -1;42485 -1;42542 -1;42646 -1;42766 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10596 B12480.69;25798 B12480.126;27355 B12480.139;27885 B12480.104;29457 B12480.75;29027 B12480.119;29530 B12480.76;31804 B12480.105;31961 B12480.77;33171 B12480.127;37359 B12480.82;35782 B12480.108;37660 B12480.136;39224 B12480.121;39562 B12480.84;39972 B12480.109;40148 B12480.85;37103 B12480.128;37412 B12480.140;39296 B12480.112;39647 B12480.91;37628 B12480.123;37722 B12480.92;40036 B12480.113;40229 B12480.93;42099 B12480.137;42183 B12480.98;42370 B12480.116;42435 B12480.99;42485 B12480.125;42542 B12480.100;42646 B12480.117;42766 B12480.101"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10593 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (100945) 16777216, degreeTerms% "10593 1;10595 -1;26635 -1;28628 -1;27991 -1;30047 -1;32674 -1;32931 -1;33477 -1;34153 -1;33171 -1;37359 -1;35782 -1;37660 -1;39224 -1;39562 -1;39972 -1;40148 -1;39163 -1;41029 -1;41161 -1;41313 -1;41206 -1;41373 -1;41944 -1;42004 -1;42099 -1;42183 -1;42370 -1;42435 -1;42485 -1;42542 -1;42646 -1;42766 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10595 B12480.69;26635 B12480.130;28628 B12480.78;27991 B12480.106;30047 B12480.135;32674 B12480.120;32931 B12480.80;33477 B12480.107;34153 B12480.81;33171 B12480.127;37359 B12480.82;35782 B12480.108;37660 B12480.136;39224 B12480.121;39562 B12480.84;39972 B12480.109;40148 B12480.85;39163 B12480.131;41029 B12480.94;41161 B12480.114;41313 B12480.95;41206 B12480.124;41373 B12480.96;41944 B12480.115;42004 B12480.97;42099 B12480.137;42183 B12480.98;42370 B12480.116;42435 B12480.99;42485 B12480.125;42542 B12480.100;42646 B12480.117;42766 B12480.101"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10593 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-834301) 67108864, degreeTerms% "10593 1;10594 -1;28144 -1;28785 -1;32727 -1;32977 -1;29391 -1;30088 -1;33952 -1;34229 -1;37103 -1;37412 -1;39296 -1;39647 -1;37628 -1;37722 -1;40036 -1;40229 -1;39163 -1;41029 -1;41161 -1;41313 -1;41206 -1;41373 -1;41944 -1;42004 -1;42099 -1;42183 -1;42370 -1;42435 -1;42485 -1;42542 -1;42646 -1;42766 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10594 B12480.69;28144 B12480.132;28785 B12480.86;32727 B12480.110;32977 B12480.87;29391 B12480.122;30088 B12480.88;33952 B12480.111;34229 B12480.89;37103 B12480.128;37412 B12480.140;39296 B12480.112;39647 B12480.91;37628 B12480.123;37722 B12480.92;40036 B12480.113;40229 B12480.93;39163 B12480.131;41029 B12480.94;41161 B12480.114;41313 B12480.95;41206 B12480.124;41373 B12480.96;41944 B12480.115;42004 B12480.97;42099 B12480.137;42183 B12480.98;42370 B12480.116;42435 B12480.99;42485 B12480.125;42542 B12480.100;42646 B12480.117;42766 B12480.101"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10600 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-377147) 67108864, degreeTerms% "10600 1;10606 -1;18767 -1;20530 -1;20573 -1;21330 -1;27359 -1;29459 -1;29531 -1;31962 -1;28629 -1;30059 -1;32932 -1;34154 -1;37361 -1;37684 -1;39563 -1;40149 -1;28783 -1;32975 -1;30087 -1;34228 -1;37414 -1;39648 -1;37723 -1;40230 -1;41028 -1;41314 -1;41372 -1;42005 -1;42184 -1;42436 -1;42543 -1;42767 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10606 B12480.69;18767 B12480.70;20530 B12480.71;20573 B12480.72;21330 B12480.73;27359 B12480.139;29459 B12480.75;29531 B12480.76;31962 B12480.77;28629 B12480.78;30059 B12480.79;32932 B12480.80;34154 B12480.81;37361 B12480.82;37684 B12480.83;39563 B12480.84;40149 B12480.85;28783 B12480.86;32975 B12480.87;30087 B12480.88;34228 B12480.89;37414 B12480.140;39648 B12480.91;37723 B12480.92;40230 B12480.93;41028 B12480.94;41314 B12480.95;41372 B12480.96;42005 B12480.97;42184 B12480.98;42436 B12480.99;42543 B12480.100;42767 B12480.101"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10600 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (579065) 33554432, degreeTerms% "10600 1;10605 -1;19174 -1;20530 -1;21154 -1;21330 -1;27909 -1;29459 -1;31806 -1;31962 -1;28006 -1;30059 -1;33485 -1;34154 -1;35797 -1;37684 -1;39973 -1;40149 -1;32725 -1;32975 -1;33951 -1;34228 -1;39297 -1;39648 -1;40037 -1;40230 -1;41160 -1;41314 -1;41943 -1;42005 -1;42371 -1;42436 -1;42647 -1;42767 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10605 B12480.69;19174 B12480.102;20530 B12480.71;21154 B12480.143;21330 B12480.73;27909 B12480.104;29459 B12480.75;31806 B12480.105;31962 B12480.77;28006 B12480.106;30059 B12480.79;33485 B12480.107;34154 B12480.81;35797 B12480.108;37684 B12480.83;39973 B12480.109;40149 B12480.85;32725 B12480.110;32975 B12480.87;33951 B12480.111;34228 B12480.89;39297 B12480.112;39648 B12480.91;40037 B12480.113;40230 B12480.93;41160 B12480.114;41314 B12480.95;41943 B12480.115;42005 B12480.97;42371 B12480.116;42436 B12480.99;42647 B12480.117;42767 B12480.101"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10600 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-246941) 67108864, degreeTerms% "10600 1;10604 -1;19653 -1;20573 -1;21154 -1;21330 -1;29028 -1;29531 -1;31806 -1;31962 -1;32675 -1;32932 -1;33485 -1;34154 -1;39225 -1;39563 -1;39973 -1;40149 -1;29389 -1;30087 -1;33951 -1;34228 -1;37629 -1;37723 -1;40037 -1;40230 -1;41205 -1;41372 -1;41943 -1;42005 -1;42486 -1;42543 -1;42647 -1;42767 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10604 B12480.69;19653 B12480.118;20573 B12480.72;21154 B12480.143;21330 B12480.73;29028 B12480.119;29531 B12480.76;31806 B12480.105;31962 B12480.77;32675 B12480.120;32932 B12480.80;33485 B12480.107;34154 B12480.81;39225 B12480.121;39563 B12480.84;39973 B12480.109;40149 B12480.85;29389 B12480.122;30087 B12480.88;33951 B12480.111;34228 B12480.89;37629 B12480.123;37723 B12480.92;40037 B12480.113;40230 B12480.93;41205 B12480.124;41372 B12480.96;41943 B12480.115;42005 B12480.97;42486 B12480.125;42543 B12480.100;42647 B12480.117;42767 B12480.101"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12640
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12656

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10600 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1697647) 67108864, degreeTerms% "10600 1;10603 -1;25830 -1;27359 -1;27909 -1;29459 -1;29028 -1;29531 -1;31806 -1;31962 -1;33223 -1;37361 -1;35797 -1;37684 -1;39225 -1;39563 -1;39973 -1;40149 -1;37105 -1;37414 -1;39297 -1;39648 -1;37629 -1;37723 -1;40037 -1;40230 -1;42120 -1;42184 -1;42371 -1;42436 -1;42486 -1;42543 -1;42647 -1;42767 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10603 B12480.69;25830 B12480.126;27359 B12480.139;27909 B12480.104;29459 B12480.75;29028 B12480.119;29531 B12480.76;31806 B12480.105;31962 B12480.77;33223 B12480.127;37361 B12480.82;35797 B12480.108;37684 B12480.83;39225 B12480.121;39563 B12480.84;39973 B12480.109;40149 B12480.85;37105 B12480.128;37414 B12480.140;39297 B12480.112;39648 B12480.91;37629 B12480.123;37723 B12480.92;40037 B12480.113;40230 B12480.93;42120 B12480.129;42184 B12480.98;42371 B12480.116;42436 B12480.99;42486 B12480.125;42543 B12480.100;42647 B12480.117;42767 B12480.101"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10600 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1570151) 67108864, degreeTerms% "10600 1;10602 -1;26644 -1;28629 -1;28006 -1;30059 -1;32675 -1;32932 -1;33485 -1;34154 -1;33223 -1;37361 -1;35797 -1;37684 -1;39225 -1;39563 -1;39973 -1;40149 -1;39154 -1;41028 -1;41160 -1;41314 -1;41205 -1;41372 -1;41943 -1;42005 -1;42120 -1;42184 -1;42371 -1;42436 -1;42486 -1;42543 -1;42647 -1;42767 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10602 B12480.69;26644 B12480.130;28629 B12480.78;28006 B12480.106;30059 B12480.79;32675 B12480.120;32932 B12480.80;33485 B12480.107;34154 B12480.81;33223 B12480.127;37361 B12480.82;35797 B12480.108;37684 B12480.83;39225 B12480.121;39563 B12480.84;39973 B12480.109;40149 B12480.85;39154 B12480.131;41028 B12480.94;41160 B12480.114;41314 B12480.95;41205 B12480.124;41372 B12480.96;41943 B12480.115;42005 B12480.97;42120 B12480.129;42184 B12480.98;42371 B12480.116;42436 B12480.99;42486 B12480.125;42543 B12480.100;42647 B12480.117;42767 B12480.101"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10600 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1523717) 67108864, degreeTerms% "10600 1;10601 -1;28142 -1;28783 -1;32725 -1;32975 -1;29389 -1;30087 -1;33951 -1;34228 -1;37105 -1;37414 -1;39297 -1;39648 -1;37629 -1;37723 -1;40037 -1;40230 -1;39154 -1;41028 -1;41160 -1;41314 -1;41205 -1;41372 -1;41943 -1;42005 -1;42120 -1;42184 -1;42371 -1;42436 -1;42486 -1;42543 -1;42647 -1;42767 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10601 B12480.69;28142 B12480.132;28783 B12480.86;32725 B12480.110;32975 B12480.87;29389 B12480.122;30087 B12480.88;33951 B12480.111;34228 B12480.89;37105 B12480.128;37414 B12480.140;39297 B12480.112;39648 B12480.91;37629 B12480.123;37723 B12480.92;40037 B12480.113;40230 B12480.93;39154 B12480.131;41028 B12480.94;41160 B12480.114;41314 B12480.95;41205 B12480.124;41372 B12480.96;41943 B12480.115;42005 B12480.97;42120 B12480.129;42184 B12480.98;42371 B12480.116;42436 B12480.99;42486 B12480.125;42543 B12480.100;42647 B12480.117;42767 B12480.101"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10607 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2094025) 67108864, degreeTerms% "10607 1;10613 -1;18768 -1;20532 -1;20570 -1;21331 -1;27356 -1;29460 -1;29527 -1;31963 -1;28632 -1;30061 -1;32934 -1;34157 -1;37362 -1;37687 -1;39565 -1;40153 -1;28781 -1;32973 -1;30085 -1;34225 -1;37409 -1;39644 -1;37720 -1;40226 -1;41031 -1;41318 -1;41371 -1;42006 -1;42185 -1;42437 -1;42540 -1;42768 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10613 B12480.69;18768 B12480.70;20532 B12480.71;20570 B12480.72;21331 B12480.73;27356 B12480.139;29460 B12480.75;29527 B12480.76;31963 B12480.77;28632 B12480.78;30061 B12480.79;32934 B12480.80;34157 B12480.81;37362 B12480.82;37687 B12480.83;39565 B12480.84;40153 B12480.85;28781 B12480.86;32973 B12480.87;30085 B12480.88;34225 B12480.89;37409 B12480.140;39644 B12480.91;37720 B12480.92;40226 B12480.93;41031 B12480.94;41318 B12480.95;41371 B12480.141;42006 B12480.142;42185 B12480.98;42437 B12480.99;42540 B12480.100;42768 B12480.101"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10607 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1560293) 33554432, degreeTerms% "10607 1;10612 -1;19193 -1;20532 -1;21160 -1;21331 -1;27925 -1;29460 -1;31807 -1;31963 -1;28024 -1;30061 -1;33506 -1;34157 -1;35817 -1;37687 -1;39975 -1;40153 -1;32723 -1;32973 -1;33948 -1;34225 -1;39293 -1;39644 -1;40033 -1;40226 -1;41163 -1;41318 -1;41947 -1;42006 -1;42372 -1;42437 -1;42648 -1;42768 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10612 B12480.69;19193 B12480.102;20532 B12480.71;21160 B12480.143;21331 B12480.73;27925 B12480.104;29460 B12480.75;31807 B12480.105;31963 B12480.77;28024 B12480.106;30061 B12480.79;33506 B12480.107;34157 B12480.81;35817 B12480.108;37687 B12480.83;39975 B12480.109;40153 B12480.85;32723 B12480.110;32973 B12480.87;33948 B12480.111;34225 B12480.89;39293 B12480.112;39644 B12480.91;40033 B12480.113;40226 B12480.93;41163 B12480.114;41318 B12480.95;41947 B12480.115;42006 B12480.142;42372 B12480.116;42437 B12480.99;42648 B12480.117;42768 B12480.101"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10607 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2994399) 67108864, degreeTerms% "10607 1;10611 -1;19620 -1;20570 -1;21160 -1;21331 -1;29009 -1;29527 -1;31807 -1;31963 -1;32678 -1;32934 -1;33506 -1;34157 -1;39227 -1;39565 -1;39975 -1;40153 -1;29361 -1;30085 -1;33948 -1;34225 -1;37607 -1;37720 -1;40033 -1;40226 -1;41204 -1;41371 -1;41947 -1;42006 -1;42483 -1;42540 -1;42648 -1;42768 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10611 B12480.69;19620 B12480.118;20570 B12480.72;21160 B12480.143;21331 B12480.73;29009 B12480.145;29527 B12480.76;31807 B12480.105;31963 B12480.77;32678 B12480.120;32934 B12480.80;33506 B12480.107;34157 B12480.81;39227 B12480.121;39565 B12480.84;39975 B12480.109;40153 B12480.85;29361 B12480.122;30085 B12480.88;33948 B12480.111;34225 B12480.89;37607 B12480.146;37720 B12480.92;40033 B12480.113;40226 B12480.93;41204 B12480.124;41371 B12480.141;41947 B12480.115;42006 B12480.142;42483 B12480.125;42540 B12480.100;42648 B12480.117;42768 B12480.101"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10607 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-519445) 33554432, degreeTerms% "10607 1;10610 -1;25806 -1;27356 -1;27925 -1;29460 -1;29009 -1;29527 -1;31807 -1;31963 -1;33190 -1;37362 -1;35817 -1;37687 -1;39227 -1;39565 -1;39975 -1;40153 -1;37100 -1;37409 -1;39293 -1;39644 -1;37607 -1;37720 -1;40033 -1;40226 -1;42121 -1;42185 -1;42372 -1;42437 -1;42483 -1;42540 -1;42648 -1;42768 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10610 B12480.69;25806 B12480.126;27356 B12480.139;27925 B12480.104;29460 B12480.75;29009 B12480.145;29527 B12480.76;31807 B12480.105;31963 B12480.77;33190 B12480.127;37362 B12480.82;35817 B12480.108;37687 B12480.83;39227 B12480.121;39565 B12480.84;39975 B12480.109;40153 B12480.85;37100 B12480.128;37409 B12480.140;39293 B12480.112;39644 B12480.91;37607 B12480.146;37720 B12480.92;40033 B12480.113;40226 B12480.93;42121 B12480.137;42185 B12480.98;42372 B12480.116;42437 B12480.99;42483 B12480.125;42540 B12480.100;42648 B12480.117;42768 B12480.101"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10607 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-3598311) 67108864, degreeTerms% "10607 1;10609 -1;26650 -1;28632 -1;28024 -1;30061 -1;32678 -1;32934 -1;33506 -1;34157 -1;33190 -1;37362 -1;35817 -1;37687 -1;39227 -1;39565 -1;39975 -1;40153 -1;39167 -1;41031 -1;41163 -1;41318 -1;41204 -1;41371 -1;41947 -1;42006 -1;42121 -1;42185 -1;42372 -1;42437 -1;42483 -1;42540 -1;42648 -1;42768 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10609 B12480.69;26650 B12480.130;28632 B12480.78;28024 B12480.106;30061 B12480.79;32678 B12480.120;32934 B12480.80;33506 B12480.107;34157 B12480.81;33190 B12480.127;37362 B12480.82;35817 B12480.108;37687 B12480.83;39227 B12480.121;39565 B12480.84;39975 B12480.109;40153 B12480.85;39167 B12480.131;41031 B12480.94;41163 B12480.114;41318 B12480.95;41204 B12480.124;41371 B12480.141;41947 B12480.115;42006 B12480.142;42121 B12480.137;42185 B12480.98;42372 B12480.116;42437 B12480.99;42483 B12480.125;42540 B12480.100;42648 B12480.117;42768 B12480.101"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10607 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1237073) 67108864, degreeTerms% "10607 1;10608 -1;28140 -1;28781 -1;32723 -1;32973 -1;29361 -1;30085 -1;33948 -1;34225 -1;37100 -1;37409 -1;39293 -1;39644 -1;37607 -1;37720 -1;40033 -1;40226 -1;39167 -1;41031 -1;41163 -1;41318 -1;41204 -1;41371 -1;41947 -1;42006 -1;42121 -1;42185 -1;42372 -1;42437 -1;42483 -1;42540 -1;42648 -1;42768 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10608 B12480.69;28140 B12480.132;28781 B12480.86;32723 B12480.110;32973 B12480.87;29361 B12480.122;30085 B12480.88;33948 B12480.111;34225 B12480.89;37100 B12480.128;37409 B12480.140;39293 B12480.112;39644 B12480.91;37607 B12480.146;37720 B12480.92;40033 B12480.113;40226 B12480.93;39167 B12480.131;41031 B12480.94;41163 B12480.114;41318 B12480.95;41204 B12480.124;41371 B12480.141;41947 B12480.115;42006 B12480.142;42121 B12480.137;42185 B12480.98;42372 B12480.116;42437 B12480.99;42483 B12480.125;42540 B12480.100;42648 B12480.117;42768 B12480.101"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10614 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-630049) 67108864, degreeTerms% "10614 1;10620 -1;18769 -1;20533 -1;20571 -1;21332 -1;27360 -1;29461 -1;29529 -1;31964 -1;28630 -1;30060 -1;32933 -1;34156 -1;37364 -1;37688 -1;39566 -1;40154 -1;28782 -1;32974 -1;30086 -1;34226 -1;37411 -1;39645 -1;37721 -1;40227 -1;41030 -1;41317 -1;41371 -1;42006 -1;42186 -1;42438 -1;42541 -1;42769 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10620 B12480.69;18769 B12480.70;20533 B12480.71;20571 B12480.72;21332 B12480.73;27360 B12480.139;29461 B12480.75;29529 B12480.76;31964 B12480.77;28630 B12480.78;30060 B12480.79;32933 B12480.80;34156 B12480.81;37364 B12480.82;37688 B12480.83;39566 B12480.84;40154 B12480.85;28782 B12480.86;32974 B12480.87;30086 B12480.88;34226 B12480.89;37411 B12480.140;39645 B12480.91;37721 B12480.92;40227 B12480.93;41030 B12480.94;41317 B12480.95;41371 B12480.96;42006 B12480.97;42186 B12480.98;42438 B12480.99;42541 B12480.100;42769 B12480.101"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10614 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-293691) 33554432, degreeTerms% "10614 1;10619 -1;19194 -1;20533 -1;21164 -1;21332 -1;27927 -1;29461 -1;31809 -1;31964 -1;28022 -1;30060 -1;33504 -1;34156 -1;35823 -1;37688 -1;39976 -1;40154 -1;32724 -1;32974 -1;33949 -1;34226 -1;39294 -1;39645 -1;40034 -1;40227 -1;41162 -1;41317 -1;41946 -1;42006 -1;42373 -1;42438 -1;42649 -1;42769 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10619 B12480.69;19194 B12480.102;20533 B12480.71;21164 B12480.143;21332 B12480.73;27927 B12480.104;29461 B12480.75;31809 B12480.105;31964 B12480.77;28022 B12480.106;30060 B12480.79;33504 B12480.107;34156 B12480.81;35823 B12480.108;37688 B12480.83;39976 B12480.109;40154 B12480.85;32724 B12480.110;32974 B12480.87;33949 B12480.111;34226 B12480.89;39294 B12480.112;39645 B12480.91;40034 B12480.113;40227 B12480.93;41162 B12480.114;41317 B12480.95;41946 B12480.115;42006 B12480.97;42373 B12480.116;42438 B12480.99;42649 B12480.117;42769 B12480.101"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10614 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-24251) 2097152, degreeTerms% "10614 1;10618 -1;19628 -1;20571 -1;21164 -1;21332 -1;29026 -1;29529 -1;31809 -1;31964 -1;32676 -1;32933 -1;33504 -1;34156 -1;39228 -1;39566 -1;39976 -1;40154 -1;29378 -1;30086 -1;33949 -1;34226 -1;37627 -1;37721 -1;40034 -1;40227 -1;41203 -1;41371 -1;41946 -1;42006 -1;42484 -1;42541 -1;42649 -1;42769 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10618 B12480.69;19628 B12480.118;20571 B12480.72;21164 B12480.143;21332 B12480.73;29026 B12480.119;29529 B12480.76;31809 B12480.105;31964 B12480.77;32676 B12480.120;32933 B12480.80;33504 B12480.107;34156 B12480.81;39228 B12480.121;39566 B12480.84;39976 B12480.109;40154 B12480.85;29378 B12480.122;30086 B12480.88;33949 B12480.111;34226 B12480.89;37627 B12480.123;37721 B12480.92;40034 B12480.113;40227 B12480.93;41203 B12480.124;41371 B12480.96;41946 B12480.115;42006 B12480.97;42484 B12480.125;42541 B12480.100;42649 B12480.117;42769 B12480.101"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10614 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-950599) 33554432, degreeTerms% "10614 1;10617 -1;25831 -1;27360 -1;27927 -1;29461 -1;29026 -1;29529 -1;31809 -1;31964 -1;33211 -1;37364 -1;35823 -1;37688 -1;39228 -1;39566 -1;39976 -1;40154 -1;37102 -1;37411 -1;39294 -1;39645 -1;37627 -1;37721 -1;40034 -1;40227 -1;42122 -1;42186 -1;42373 -1;42438 -1;42484 -1;42541 -1;42649 -1;42769 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10617 B12480.69;25831 B12480.126;27360 B12480.139;27927 B12480.104;29461 B12480.75;29026 B12480.119;29529 B12480.76;31809 B12480.105;31964 B12480.77;33211 B12480.127;37364 B12480.82;35823 B12480.108;37688 B12480.83;39228 B12480.121;39566 B12480.84;39976 B12480.109;40154 B12480.85;37102 B12480.128;37411 B12480.140;39294 B12480.112;39645 B12480.91;37627 B12480.123;37721 B12480.92;40034 B12480.113;40227 B12480.93;42122 B12480.129;42186 B12480.98;42373 B12480.116;42438 B12480.99;42484 B12480.125;42541 B12480.100;42649 B12480.117;42769 B12480.101"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10614 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-130907) 67108864, degreeTerms% "10614 1;10616 -1;26614 -1;28630 -1;28022 -1;30060 -1;32676 -1;32933 -1;33504 -1;34156 -1;33211 -1;37364 -1;35823 -1;37688 -1;39228 -1;39566 -1;39976 -1;40154 -1;39137 -1;41030 -1;41162 -1;41317 -1;41203 -1;41371 -1;41946 -1;42006 -1;42122 -1;42186 -1;42373 -1;42438 -1;42484 -1;42541 -1;42649 -1;42769 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10616 B12480.69;26614 B12480.130;28630 B12480.78;28022 B12480.106;30060 B12480.79;32676 B12480.120;32933 B12480.80;33504 B12480.107;34156 B12480.81;33211 B12480.127;37364 B12480.82;35823 B12480.108;37688 B12480.83;39228 B12480.121;39566 B12480.84;39976 B12480.109;40154 B12480.85;39137 B12480.131;41030 B12480.94;41162 B12480.114;41317 B12480.95;41203 B12480.124;41371 B12480.96;41946 B12480.115;42006 B12480.97;42122 B12480.129;42186 B12480.98;42373 B12480.116;42438 B12480.99;42484 B12480.125;42541 B12480.100;42649 B12480.117;42769 B12480.101"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10614 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-102653) 4194304, degreeTerms% "10614 1;10615 -1;28141 -1;28782 -1;32724 -1;32974 -1;29378 -1;30086 -1;33949 -1;34226 -1;37102 -1;37411 -1;39294 -1;39645 -1;37627 -1;37721 -1;40034 -1;40227 -1;39137 -1;41030 -1;41162 -1;41317 -1;41203 -1;41371 -1;41946 -1;42006 -1;42122 -1;42186 -1;42373 -1;42438 -1;42484 -1;42541 -1;42649 -1;42769 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10615 B12480.69;28141 B12480.132;28782 B12480.86;32724 B12480.110;32974 B12480.87;29378 B12480.122;30086 B12480.88;33949 B12480.111;34226 B12480.89;37102 B12480.128;37411 B12480.140;39294 B12480.112;39645 B12480.91;37627 B12480.123;37721 B12480.92;40034 B12480.113;40227 B12480.93;39137 B12480.131;41030 B12480.94;41162 B12480.114;41317 B12480.95;41203 B12480.124;41371 B12480.96;41946 B12480.115;42006 B12480.97;42122 B12480.129;42186 B12480.98;42373 B12480.116;42438 B12480.99;42484 B12480.125;42541 B12480.100;42649 B12480.117;42769 B12480.101"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10621 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1531521) 67108864, degreeTerms% "10621 1;10627 -1;18776 -1;20534 -1;20582 -1;21333 -1;27365 -1;29463 -1;29541 -1;31966 -1;28633 -1;30031 -1;32936 -1;34159 -1;37373 -1;37675 -1;39569 -1;40164 -1;28820 -1;32994 -1;30117 -1;34250 -1;37422 -1;39660 -1;37730 -1;40238 -1;41042 -1;41327 -1;41384 -1;42012 -1;42208 -1;42439 -1;42551 -1;42770 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10627 B12480.69;18776 B12480.70;20534 B12480.71;20582 B12480.72;21333 B12480.73;27365 B12480.74;29463 B12480.75;29541 B12480.76;31966 B12480.77;28633 B12480.78;30031 B12480.135;32936 B12480.80;34159 B12480.81;37373 B12480.82;37675 B12480.136;39569 B12480.84;40164 B12480.85;28820 B12480.86;32994 B12480.87;30117 B12480.88;34250 B12480.89;37422 B12480.90;39660 B12480.91;37730 B12480.92;40238 B12480.93;41042 B12480.94;41327 B12480.95;41384 B12480.96;42012 B12480.97;42208 B12480.98;42439 B12480.99;42551 B12480.100;42770 B12480.101"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows12656
end
end
