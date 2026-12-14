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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayDegreeMaskMoves.Rows12096
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887
public import ENReplay.Keys.P019
public import ENReplay.Keys.P032
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P050
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055
public import ENReplay.Keys.P057
public import ENReplay.Keys.P061
public import ENReplay.Keys.P063
public import ENReplay.Keys.P064
public import ENReplay.Keys.P065
public import ENReplay.Keys.P066
public import ENReplay.Keys.P067
public import ENReplay.Keys.P068

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows12224

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10124 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (180577) 33554432, degreeTerms% "10124 1;10127 -1;24238 -1;25021 -1;28391 -1;28868 -1;28394 -1;28871 -1;31487 -1;31605 -1;32709 -1;35092 -1;37332 -1;37454 -1;38558 -1;38686 -1;39543 -1;39739 -1;32710 -1;35093 -1;38561 -1;38689 -1;37336 -1;37458 -1;39548 -1;39744 -1;41145 -1;41466 -1;41669 -1;41774 -1;41671 -1;41776 -1;41851 -1;41891 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10127 B12096.75;24238 B12096.132;25021 B12096.80;28391 B12096.110;28868 B12096.81;28394 B12096.125;28871 B12096.82;31487 B12096.111;31605 B12096.83;32709 B12096.133;35092 B12096.88;37332 B12096.114;37454 B12096.89;38558 B12096.127;38686 B12096.90;39543 B12096.115;39739 B12096.91;32710 B12096.134;35093 B12096.96;38561 B12096.118;38689 B12096.97;37336 B12096.129;37458 B12096.142;39548 B12096.119;39744 B12096.99;41145 B12096.135;41466 B12096.145;41669 B12096.122;41774 B12096.105;41671 B12096.131;41776 B12096.106;41851 B12096.123;41891 B12096.107"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10124 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-69127) 8388608, degreeTerms% "10124 1;10126 -1;26579 -1;27707 -1;29153 -1;29880 -1;32297 -1;32497 -1;33476 -1;33789 -1;32709 -1;35092 -1;37332 -1;37454 -1;38558 -1;38686 -1;39543 -1;39739 -1;38825 -1;40904 -1;41028 -1;41096 -1;41033 -1;41098 -1;41372 -1;41429 -1;41145 -1;41466 -1;41669 -1;41774 -1;41671 -1;41776 -1;41851 -1;41891 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10126 B12096.75;26579 B12096.136;27707 B12096.154;29153 B12096.112;29880 B12096.141;32297 B12096.126;32497 B12096.86;33476 B12096.113;33789 B12096.87;32709 B12096.133;35092 B12096.88;37332 B12096.114;37454 B12096.89;38558 B12096.127;38686 B12096.90;39543 B12096.115;39739 B12096.91;38825 B12096.137;40904 B12096.143;41028 B12096.120;41096 B12096.156;41033 B12096.130;41098 B12096.144;41372 B12096.121;41429 B12096.103;41145 B12096.135;41466 B12096.145;41669 B12096.122;41774 B12096.105;41671 B12096.131;41776 B12096.106;41851 B12096.123;41891 B12096.107"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10124 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1749) 524288, degreeTerms% "10124 1;10125 -1;26581 -1;27709 -1;32301 -1;32500 -1;29192 -1;29885 -1;33480 -1;33793 -1;32710 -1;35093 -1;38561 -1;38689 -1;37336 -1;37458 -1;39548 -1;39744 -1;38825 -1;40904 -1;41028 -1;41096 -1;41033 -1;41098 -1;41372 -1;41429 -1;41145 -1;41466 -1;41669 -1;41774 -1;41671 -1;41776 -1;41851 -1;41891 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10125 B12096.75;26581 B12096.138;27709 B12096.147;32301 B12096.116;32500 B12096.93;29192 B12096.128;29885 B12096.155;33480 B12096.117;33793 B12096.95;32710 B12096.134;35093 B12096.96;38561 B12096.118;38689 B12096.97;37336 B12096.129;37458 B12096.142;39548 B12096.119;39744 B12096.99;38825 B12096.137;40904 B12096.143;41028 B12096.120;41096 B12096.156;41033 B12096.130;41098 B12096.144;41372 B12096.121;41429 B12096.103;41145 B12096.135;41466 B12096.145;41669 B12096.122;41774 B12096.105;41671 B12096.131;41776 B12096.106;41851 B12096.123;41891 B12096.107"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10131 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-160289) 8388608, degreeTerms% "10131 1;10137 -1;18357 -1;20335 -1;20337 -1;21243 -1;25023 -1;28870 -1;28872 -1;31607 -1;27708 -1;29882 -1;32498 -1;33790 -1;35095 -1;37456 -1;38687 -1;39740 -1;27705 -1;32499 -1;29883 -1;33792 -1;35094 -1;38690 -1;37460 -1;39745 -1;40906 -1;41097 -1;41099 -1;41430 -1;41468 -1;41775 -1;41777 -1;41892 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10137 B12096.75;18357 B12096.76;20335 B12096.77;20337 B12096.78;21243 B12096.79;25023 B12096.80;28870 B12096.81;28872 B12096.82;31607 B12096.83;27708 B12096.154;29882 B12096.141;32498 B12096.86;33790 B12096.87;35095 B12096.88;37456 B12096.89;38687 B12096.90;39740 B12096.91;27705 B12096.147;32499 B12096.93;29883 B12096.155;33792 B12096.95;35094 B12096.96;38690 B12096.97;37460 B12096.142;39745 B12096.99;40906 B12096.158;41097 B12096.156;41099 B12096.144;41430 B12096.103;41468 B12096.149;41775 B12096.105;41777 B12096.106;41892 B12096.107"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10131 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-140267) 8388608, degreeTerms% "10131 1;10136 -1;19572 -1;20335 -1;21146 -1;21243 -1;28393 -1;28870 -1;31489 -1;31607 -1;29170 -1;29882 -1;33477 -1;33790 -1;37334 -1;37456 -1;39544 -1;39740 -1;32299 -1;32499 -1;33479 -1;33792 -1;38562 -1;38690 -1;39549 -1;39745 -1;41029 -1;41097 -1;41373 -1;41430 -1;41670 -1;41775 -1;41852 -1;41892 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10136 B12096.75;19572 B12096.108;20335 B12096.77;21146 B12096.109;21243 B12096.79;28393 B12096.110;28870 B12096.81;31489 B12096.111;31607 B12096.83;29170 B12096.112;29882 B12096.141;33477 B12096.113;33790 B12096.87;37334 B12096.114;37456 B12096.89;39544 B12096.115;39740 B12096.91;32299 B12096.116;32499 B12096.93;33479 B12096.117;33792 B12096.95;38562 B12096.118;38690 B12096.97;39549 B12096.119;39745 B12096.99;41029 B12096.120;41097 B12096.156;41373 B12096.121;41430 B12096.103;41670 B12096.122;41775 B12096.105;41852 B12096.123;41892 B12096.107"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10131 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-125) 8192, degreeTerms% "10131 1;10135 -1;19594 -1;20337 -1;21146 -1;21243 -1;28395 -1;28872 -1;31489 -1;31607 -1;32298 -1;32498 -1;33477 -1;33790 -1;38559 -1;38687 -1;39544 -1;39740 -1;29190 -1;29883 -1;33479 -1;33792 -1;37338 -1;37460 -1;39549 -1;39745 -1;41032 -1;41099 -1;41373 -1;41430 -1;41672 -1;41777 -1;41852 -1;41892 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10135 B12096.75;19594 B12096.124;20337 B12096.78;21146 B12096.109;21243 B12096.79;28395 B12096.125;28872 B12096.82;31489 B12096.111;31607 B12096.83;32298 B12096.126;32498 B12096.86;33477 B12096.113;33790 B12096.87;38559 B12096.127;38687 B12096.90;39544 B12096.115;39740 B12096.91;29190 B12096.128;29883 B12096.155;33479 B12096.117;33792 B12096.95;37338 B12096.129;37460 B12096.142;39549 B12096.119;39745 B12096.99;41032 B12096.130;41099 B12096.144;41373 B12096.121;41430 B12096.103;41672 B12096.131;41777 B12096.106;41852 B12096.123;41892 B12096.107"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10131 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-177495) 33554432, degreeTerms% "10131 1;10134 -1;24242 -1;25023 -1;28393 -1;28870 -1;28395 -1;28872 -1;31489 -1;31607 -1;32718 -1;35095 -1;37334 -1;37456 -1;38559 -1;38687 -1;39544 -1;39740 -1;32713 -1;35094 -1;38562 -1;38690 -1;37338 -1;37460 -1;39549 -1;39745 -1;41149 -1;41468 -1;41670 -1;41775 -1;41672 -1;41777 -1;41852 -1;41892 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10134 B12096.75;24242 B12096.132;25023 B12096.80;28393 B12096.110;28870 B12096.81;28395 B12096.125;28872 B12096.82;31489 B12096.111;31607 B12096.83;32718 B12096.133;35095 B12096.88;37334 B12096.114;37456 B12096.89;38559 B12096.127;38687 B12096.90;39544 B12096.115;39740 B12096.91;32713 B12096.134;35094 B12096.96;38562 B12096.118;38690 B12096.97;37338 B12096.129;37460 B12096.142;39549 B12096.119;39745 B12096.99;41149 B12096.150;41468 B12096.149;41670 B12096.122;41775 B12096.105;41672 B12096.131;41777 B12096.106;41852 B12096.123;41892 B12096.107"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10131 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-159123) 33554432, degreeTerms% "10131 1;10133 -1;26580 -1;27708 -1;29170 -1;29882 -1;32298 -1;32498 -1;33477 -1;33790 -1;32718 -1;35095 -1;37334 -1;37456 -1;38559 -1;38687 -1;39544 -1;39740 -1;38811 -1;40906 -1;41029 -1;41097 -1;41032 -1;41099 -1;41373 -1;41430 -1;41149 -1;41468 -1;41670 -1;41775 -1;41672 -1;41777 -1;41852 -1;41892 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10133 B12096.75;26580 B12096.136;27708 B12096.154;29170 B12096.112;29882 B12096.141;32298 B12096.126;32498 B12096.86;33477 B12096.113;33790 B12096.87;32718 B12096.133;35095 B12096.88;37334 B12096.114;37456 B12096.89;38559 B12096.127;38687 B12096.90;39544 B12096.115;39740 B12096.91;38811 B12096.151;40906 B12096.158;41029 B12096.120;41097 B12096.156;41032 B12096.130;41099 B12096.144;41373 B12096.121;41430 B12096.103;41149 B12096.150;41468 B12096.149;41670 B12096.122;41775 B12096.105;41672 B12096.131;41777 B12096.106;41852 B12096.123;41892 B12096.107"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10131 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-540607) 33554432, degreeTerms% "10131 1;10132 -1;26555 -1;27705 -1;32299 -1;32499 -1;29190 -1;29883 -1;33479 -1;33792 -1;32713 -1;35094 -1;38562 -1;38690 -1;37338 -1;37460 -1;39549 -1;39745 -1;38811 -1;40906 -1;41029 -1;41097 -1;41032 -1;41099 -1;41373 -1;41430 -1;41149 -1;41468 -1;41670 -1;41775 -1;41672 -1;41777 -1;41852 -1;41892 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10132 B12096.75;26555 B12096.138;27705 B12096.147;32299 B12096.116;32499 B12096.93;29190 B12096.128;29883 B12096.155;33479 B12096.117;33792 B12096.95;32713 B12096.134;35094 B12096.96;38562 B12096.118;38690 B12096.97;37338 B12096.129;37460 B12096.142;39549 B12096.119;39745 B12096.99;38811 B12096.151;40906 B12096.158;41029 B12096.120;41097 B12096.156;41032 B12096.130;41099 B12096.144;41373 B12096.121;41430 B12096.103;41149 B12096.150;41468 B12096.149;41670 B12096.122;41775 B12096.105;41672 B12096.131;41777 B12096.106;41852 B12096.123;41892 B12096.107"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10138 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1417259) 67108864, degreeTerms% "10138 1;10144 -1;18358 -1;20338 -1;20344 -1;21244 -1;25034 -1;28883 -1;28891 -1;31609 -1;27690 -1;29866 -1;32485 -1;33776 -1;35096 -1;37461 -1;38691 -1;39746 -1;27710 -1;32502 -1;29886 -1;33795 -1;35111 -1;38698 -1;37471 -1;39756 -1;40900 -1;41090 -1;41100 -1;41431 -1;41469 -1;41778 -1;41788 -1;41893 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10144 B12096.75;18358 B12096.76;20338 B12096.77;20344 B12096.78;21244 B12096.79;25034 B12096.80;28883 B12096.81;28891 B12096.82;31609 B12096.83;27690 B12096.154;29866 B12096.141;32485 B12096.86;33776 B12096.87;35096 B12096.88;37461 B12096.89;38691 B12096.90;39746 B12096.91;27710 B12096.147;32502 B12096.93;29886 B12096.94;33795 B12096.95;35111 B12096.96;38698 B12096.97;37471 B12096.142;39756 B12096.99;40900 B12096.146;41090 B12096.101;41100 B12096.102;41431 B12096.103;41469 B12096.145;41778 B12096.105;41788 B12096.106;41893 B12096.107"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10138 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1285683) 67108864, degreeTerms% "10138 1;10143 -1;19595 -1;20338 -1;21147 -1;21244 -1;28397 -1;28883 -1;31491 -1;31609 -1;29175 -1;29866 -1;33463 -1;33776 -1;37339 -1;37461 -1;39550 -1;39746 -1;32303 -1;32502 -1;33482 -1;33795 -1;38574 -1;38698 -1;39560 -1;39756 -1;41015 -1;41090 -1;41374 -1;41431 -1;41673 -1;41778 -1;41853 -1;41893 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10143 B12096.75;19595 B12096.108;20338 B12096.77;21147 B12096.109;21244 B12096.79;28397 B12096.110;28883 B12096.81;31491 B12096.111;31609 B12096.83;29175 B12096.112;29866 B12096.141;33463 B12096.113;33776 B12096.87;37339 B12096.114;37461 B12096.89;39550 B12096.115;39746 B12096.91;32303 B12096.116;32502 B12096.93;33482 B12096.117;33795 B12096.95;38574 B12096.118;38698 B12096.97;39560 B12096.119;39756 B12096.99;41015 B12096.120;41090 B12096.101;41374 B12096.121;41431 B12096.103;41673 B12096.122;41778 B12096.105;41853 B12096.123;41893 B12096.107"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10138 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-586487) 33554432, degreeTerms% "10138 1;10142 -1;19599 -1;20344 -1;21147 -1;21244 -1;28405 -1;28891 -1;31491 -1;31609 -1;32286 -1;32485 -1;33463 -1;33776 -1;38565 -1;38691 -1;39550 -1;39746 -1;29193 -1;29886 -1;33482 -1;33795 -1;37358 -1;37471 -1;39560 -1;39756 -1;41034 -1;41100 -1;41374 -1;41431 -1;41683 -1;41788 -1;41853 -1;41893 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10142 B12096.75;19599 B12096.124;20344 B12096.78;21147 B12096.109;21244 B12096.79;28405 B12096.125;28891 B12096.82;31491 B12096.111;31609 B12096.83;32286 B12096.126;32485 B12096.86;33463 B12096.113;33776 B12096.87;38565 B12096.127;38691 B12096.90;39550 B12096.115;39746 B12096.91;29193 B12096.128;29886 B12096.94;33482 B12096.117;33795 B12096.95;37358 B12096.129;37471 B12096.142;39560 B12096.119;39756 B12096.99;41034 B12096.130;41100 B12096.102;41374 B12096.121;41431 B12096.103;41683 B12096.131;41788 B12096.106;41853 B12096.123;41893 B12096.107"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10138 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1091059) 67108864, degreeTerms% "10138 1;10141 -1;24262 -1;25034 -1;28397 -1;28883 -1;28405 -1;28891 -1;31491 -1;31609 -1;32746 -1;35096 -1;37339 -1;37461 -1;38565 -1;38691 -1;39550 -1;39746 -1;32768 -1;35111 -1;38574 -1;38698 -1;37358 -1;37471 -1;39560 -1;39756 -1;41166 -1;41469 -1;41673 -1;41778 -1;41683 -1;41788 -1;41853 -1;41893 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10141 B12096.75;24262 B12096.132;25034 B12096.80;28397 B12096.110;28883 B12096.81;28405 B12096.125;28891 B12096.82;31491 B12096.111;31609 B12096.83;32746 B12096.133;35096 B12096.88;37339 B12096.114;37461 B12096.89;38565 B12096.127;38691 B12096.90;39550 B12096.115;39746 B12096.91;32768 B12096.134;35111 B12096.96;38574 B12096.118;38698 B12096.97;37358 B12096.129;37471 B12096.142;39560 B12096.119;39756 B12096.99;41166 B12096.135;41469 B12096.145;41673 B12096.122;41778 B12096.105;41683 B12096.131;41788 B12096.106;41853 B12096.123;41893 B12096.107"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10138 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-492053) 33554432, degreeTerms% "10138 1;10140 -1;26542 -1;27690 -1;29175 -1;29866 -1;32286 -1;32485 -1;33463 -1;33776 -1;32746 -1;35096 -1;37339 -1;37461 -1;38565 -1;38691 -1;39550 -1;39746 -1;38796 -1;40900 -1;41015 -1;41090 -1;41034 -1;41100 -1;41374 -1;41431 -1;41166 -1;41469 -1;41673 -1;41778 -1;41683 -1;41788 -1;41853 -1;41893 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10140 B12096.75;26542 B12096.136;27690 B12096.154;29175 B12096.112;29866 B12096.141;32286 B12096.126;32485 B12096.86;33463 B12096.113;33776 B12096.87;32746 B12096.133;35096 B12096.88;37339 B12096.114;37461 B12096.89;38565 B12096.127;38691 B12096.90;39550 B12096.115;39746 B12096.91;38796 B12096.137;40900 B12096.146;41015 B12096.120;41090 B12096.101;41034 B12096.130;41100 B12096.102;41374 B12096.121;41431 B12096.103;41166 B12096.135;41469 B12096.145;41673 B12096.122;41778 B12096.105;41683 B12096.131;41788 B12096.106;41853 B12096.123;41893 B12096.107"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10138 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-603133) 67108864, degreeTerms% "10138 1;10139 -1;26587 -1;27710 -1;32303 -1;32502 -1;29193 -1;29886 -1;33482 -1;33795 -1;32768 -1;35111 -1;38574 -1;38698 -1;37358 -1;37471 -1;39560 -1;39756 -1;38796 -1;40900 -1;41015 -1;41090 -1;41034 -1;41100 -1;41374 -1;41431 -1;41166 -1;41469 -1;41673 -1;41778 -1;41683 -1;41788 -1;41853 -1;41893 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10139 B12096.75;26587 B12096.138;27710 B12096.147;32303 B12096.116;32502 B12096.93;29193 B12096.128;29886 B12096.94;33482 B12096.117;33795 B12096.95;32768 B12096.134;35111 B12096.96;38574 B12096.118;38698 B12096.97;37358 B12096.129;37471 B12096.142;39560 B12096.119;39756 B12096.99;38796 B12096.137;40900 B12096.146;41015 B12096.120;41090 B12096.101;41034 B12096.130;41100 B12096.102;41374 B12096.121;41431 B12096.103;41166 B12096.135;41469 B12096.145;41673 B12096.122;41778 B12096.105;41683 B12096.131;41788 B12096.106;41853 B12096.123;41893 B12096.107"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10145 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1303767) 67108864, degreeTerms% "10145 1;10149 -1;18359 -1;20339 -2;21245 -1;25035 -1;28884 -2;31610 -1;27694 -2;29870 -2;32488 -2;33778 -2;35098 -2;37463 -2;38692 -2;39747 -2;40901 -1;41092 -2;41432 -1;41470 -1;41779 -2;41894 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10149 B12096.139;18359 B12096.76;20339 B12096.77;20339 B12096.78;21245 B12096.79;25035 B12096.80;28884 B12096.81;28884 B12096.82;31610 B12096.83;27694 B12096.154;29870 B12096.141;32488 B12096.86;33778 B12096.87;35098 B12096.88;37463 B12096.89;38692 B12096.90;39747 B12096.91;27694 B12096.147;32488 B12096.93;29870 B12096.155;33778 B12096.95;35098 B12096.96;38692 B12096.97;37463 B12096.142;39747 B12096.99;40901 B12096.146;41092 B12096.101;41092 B12096.102;41432 B12096.103;41470 B12096.145;41779 B12096.105;41779 B12096.106;41894 B12096.107"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12224
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12240

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10145 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1169547) 67108864, degreeTerms% "10145 1;10148 -1;19596 -1;20339 -1;21148 -1;21245 -1;28398 -1;28884 -1;31492 -1;31610 -1;29178 -1;29870 -1;33465 -2;33778 -2;37341 -1;37463 -1;39551 -2;39747 -2;32288 -1;32488 -1;38566 -1;38692 -1;41017 -1;41092 -1;41375 -1;41432 -1;41674 -1;41779 -1;41854 -1;41894 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10148 B12096.139;19596 B12096.108;20339 B12096.77;21148 B12096.109;21245 B12096.79;28398 B12096.110;28884 B12096.81;31492 B12096.111;31610 B12096.83;29178 B12096.112;29870 B12096.141;33465 B12096.113;33778 B12096.87;37341 B12096.114;37463 B12096.89;39551 B12096.115;39747 B12096.91;32288 B12096.116;32488 B12096.93;33465 B12096.117;33778 B12096.95;38566 B12096.118;38692 B12096.97;39551 B12096.119;39747 B12096.99;41017 B12096.120;41092 B12096.101;41375 B12096.121;41432 B12096.103;41674 B12096.122;41779 B12096.105;41854 B12096.123;41894 B12096.107"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10145 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1169547) 67108864, degreeTerms% "10145 1;10148 -1;19596 -1;20339 -1;21148 -1;21245 -1;28398 -1;28884 -1;31492 -1;31610 -1;32288 -1;32488 -1;33465 -2;33778 -2;38566 -1;38692 -1;39551 -2;39747 -2;29178 -1;29870 -1;37341 -1;37463 -1;41017 -1;41092 -1;41375 -1;41432 -1;41674 -1;41779 -1;41854 -1;41894 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10148 B12096.139;19596 B12096.108;20339 B12096.77;21148 B12096.109;21245 B12096.79;28398 B12096.110;28884 B12096.81;31492 B12096.111;31610 B12096.83;29178 B12096.112;29870 B12096.141;33465 B12096.113;33778 B12096.87;37341 B12096.114;37463 B12096.89;39551 B12096.115;39747 B12096.91;32288 B12096.116;32488 B12096.93;33465 B12096.117;33778 B12096.95;38566 B12096.118;38692 B12096.97;39551 B12096.119;39747 B12096.99;41017 B12096.120;41092 B12096.101;41375 B12096.121;41432 B12096.103;41674 B12096.122;41779 B12096.105;41854 B12096.123;41894 B12096.107"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10145 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-743747) 33554432, degreeTerms% "10145 1;10147 -1;24263 -1;25035 -1;28398 -2;28884 -2;31492 -1;31610 -1;32750 -2;35098 -2;37341 -2;37463 -2;38566 -2;38692 -2;39551 -2;39747 -2;41167 -1;41470 -1;41674 -2;41779 -2;41854 -1;41894 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10147 B12096.139;24263 B12096.132;25035 B12096.80;28398 B12096.110;28884 B12096.81;28398 B12096.125;28884 B12096.82;31492 B12096.111;31610 B12096.83;32750 B12096.133;35098 B12096.88;37341 B12096.114;37463 B12096.89;38566 B12096.127;38692 B12096.90;39551 B12096.115;39747 B12096.91;32750 B12096.134;35098 B12096.96;38566 B12096.118;38692 B12096.97;37341 B12096.129;37463 B12096.142;39551 B12096.119;39747 B12096.99;41167 B12096.135;41470 B12096.145;41674 B12096.122;41779 B12096.105;41674 B12096.131;41779 B12096.106;41854 B12096.123;41894 B12096.107"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10145 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (46235) 16777216, degreeTerms% "10145 1;10146 -1;26548 -1;27694 -1;29178 -1;29870 -1;32288 -1;32488 -1;33465 -1;33778 -1;32750 -1;35098 -1;37341 -1;37463 -1;38566 -1;38692 -1;39551 -1;39747 -1;38799 -1;40901 -1;41017 -2;41092 -2;41375 -1;41432 -1;41167 -1;41470 -1;41674 -2;41779 -2;41854 -1;41894 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10146 B12096.139;26548 B12096.136;27694 B12096.154;29178 B12096.112;29870 B12096.141;32288 B12096.126;32488 B12096.86;33465 B12096.113;33778 B12096.87;32750 B12096.133;35098 B12096.88;37341 B12096.114;37463 B12096.89;38566 B12096.127;38692 B12096.90;39551 B12096.115;39747 B12096.91;38799 B12096.137;40901 B12096.146;41017 B12096.120;41092 B12096.101;41017 B12096.130;41092 B12096.102;41375 B12096.121;41432 B12096.103;41167 B12096.135;41470 B12096.145;41674 B12096.122;41779 B12096.105;41674 B12096.131;41779 B12096.106;41854 B12096.123;41894 B12096.107"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10145 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (46235) 16777216, degreeTerms% "10145 1;10146 -1;26548 -1;27694 -1;32288 -1;32488 -1;29178 -1;29870 -1;33465 -1;33778 -1;32750 -1;35098 -1;38566 -1;38692 -1;37341 -1;37463 -1;39551 -1;39747 -1;38799 -1;40901 -1;41017 -2;41092 -2;41375 -1;41432 -1;41167 -1;41470 -1;41674 -2;41779 -2;41854 -1;41894 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10146 B12096.139;26548 B12096.136;27694 B12096.154;29178 B12096.112;29870 B12096.141;32288 B12096.126;32488 B12096.86;33465 B12096.113;33778 B12096.87;32750 B12096.133;35098 B12096.88;37341 B12096.114;37463 B12096.89;38566 B12096.127;38692 B12096.90;39551 B12096.115;39747 B12096.91;38799 B12096.137;40901 B12096.146;41017 B12096.120;41092 B12096.101;41017 B12096.130;41092 B12096.102;41375 B12096.121;41432 B12096.103;41167 B12096.135;41470 B12096.145;41674 B12096.122;41779 B12096.105;41674 B12096.131;41779 B12096.106;41854 B12096.123;41894 B12096.107"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10150 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1014239) 33554432, degreeTerms% "10150 1;10156 -1;18361 -1;20340 -1;20349 -1;21246 -1;25037 -1;28885 -1;28895 -1;31611 -1;27698 -1;29871 -1;32489 -1;33780 -1;35100 -1;37464 -1;38693 -1;39749 -1;27716 -1;32506 -1;29890 -1;33801 -1;35114 -1;38702 -1;37475 -1;39763 -1;40905 -1;41094 -1;41104 -1;41437 -1;41474 -1;41784 -1;41795 -1;41897 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10156 B12096.75;18361 B12096.76;20340 B12096.77;20349 B12096.78;21246 B12096.79;25037 B12096.80;28885 B12096.81;28895 B12096.82;31611 B12096.83;27698 B12096.154;29871 B12096.141;32489 B12096.86;33780 B12096.87;35100 B12096.88;37464 B12096.89;38693 B12096.90;39749 B12096.91;27716 B12096.147;32506 B12096.93;29890 B12096.94;33801 B12096.95;35114 B12096.96;38702 B12096.97;37475 B12096.142;39763 B12096.99;40905 B12096.157;41094 B12096.101;41104 B12096.144;41437 B12096.103;41474 B12096.145;41784 B12096.105;41795 B12096.106;41897 B12096.107"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10150 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-736327) 33554432, degreeTerms% "10150 1;10155 -1;19565 -1;20340 -1;21149 -1;21246 -1;28399 -1;28885 -1;31493 -1;31611 -1;29151 -1;29871 -1;33467 -1;33780 -1;37342 -1;37464 -1;39553 -1;39749 -1;32308 -1;32506 -1;33488 -1;33801 -1;38578 -1;38702 -1;39567 -1;39763 -1;41019 -1;41094 -1;41380 -1;41437 -1;41679 -1;41784 -1;41857 -1;41897 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10155 B12096.75;19565 B12096.108;20340 B12096.77;21149 B12096.109;21246 B12096.79;28399 B12096.110;28885 B12096.81;31493 B12096.111;31611 B12096.83;29151 B12096.112;29871 B12096.141;33467 B12096.113;33780 B12096.87;37342 B12096.114;37464 B12096.89;39553 B12096.115;39749 B12096.91;32308 B12096.116;32506 B12096.93;33488 B12096.117;33801 B12096.95;38578 B12096.118;38702 B12096.97;39567 B12096.119;39763 B12096.99;41019 B12096.120;41094 B12096.101;41380 B12096.121;41437 B12096.103;41679 B12096.122;41784 B12096.105;41857 B12096.123;41897 B12096.107"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10150 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1079021) 67108864, degreeTerms% "10150 1;10154 -1;19600 -1;20349 -1;21149 -1;21246 -1;28409 -1;28895 -1;31493 -1;31611 -1;32289 -1;32489 -1;33467 -1;33780 -1;38567 -1;38693 -1;39553 -1;39749 -1;29196 -1;29890 -1;33488 -1;33801 -1;37363 -1;37475 -1;39567 -1;39763 -1;41041 -1;41104 -1;41380 -1;41437 -1;41690 -1;41795 -1;41857 -1;41897 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10154 B12096.75;19600 B12096.124;20349 B12096.78;21149 B12096.109;21246 B12096.79;28409 B12096.125;28895 B12096.82;31493 B12096.111;31611 B12096.83;32289 B12096.126;32489 B12096.86;33467 B12096.113;33780 B12096.87;38567 B12096.127;38693 B12096.90;39553 B12096.115;39749 B12096.91;29196 B12096.128;29890 B12096.94;33488 B12096.117;33801 B12096.95;37363 B12096.129;37475 B12096.142;39567 B12096.119;39763 B12096.99;41041 B12096.130;41104 B12096.144;41380 B12096.121;41437 B12096.103;41690 B12096.131;41795 B12096.106;41857 B12096.123;41897 B12096.107"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10150 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1517511) 67108864, degreeTerms% "10150 1;10153 -1;24248 -1;25037 -1;28399 -1;28885 -1;28409 -1;28895 -1;31493 -1;31611 -1;32722 -1;35100 -1;37342 -1;37464 -1;38567 -1;38693 -1;39553 -1;39749 -1;32735 -1;35114 -1;38578 -1;38702 -1;37363 -1;37475 -1;39567 -1;39763 -1;41158 -1;41474 -1;41679 -1;41784 -1;41690 -1;41795 -1;41857 -1;41897 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10153 B12096.75;24248 B12096.132;25037 B12096.80;28399 B12096.110;28885 B12096.81;28409 B12096.125;28895 B12096.82;31493 B12096.111;31611 B12096.83;32722 B12096.133;35100 B12096.88;37342 B12096.114;37464 B12096.89;38567 B12096.127;38693 B12096.90;39553 B12096.115;39749 B12096.91;32735 B12096.134;35114 B12096.96;38578 B12096.118;38702 B12096.97;37363 B12096.129;37475 B12096.142;39567 B12096.119;39763 B12096.99;41158 B12096.135;41474 B12096.145;41679 B12096.122;41784 B12096.105;41690 B12096.131;41795 B12096.106;41857 B12096.123;41897 B12096.107"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10150 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1083269) 67108864, degreeTerms% "10150 1;10152 -1;26549 -1;27698 -1;29151 -1;29871 -1;32289 -1;32489 -1;33467 -1;33780 -1;32722 -1;35100 -1;37342 -1;37464 -1;38567 -1;38693 -1;39553 -1;39749 -1;38805 -1;40905 -1;41019 -1;41094 -1;41041 -1;41104 -1;41380 -1;41437 -1;41158 -1;41474 -1;41679 -1;41784 -1;41690 -1;41795 -1;41857 -1;41897 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10152 B12096.75;26549 B12096.136;27698 B12096.154;29151 B12096.112;29871 B12096.141;32289 B12096.126;32489 B12096.86;33467 B12096.113;33780 B12096.87;32722 B12096.133;35100 B12096.88;37342 B12096.114;37464 B12096.89;38567 B12096.127;38693 B12096.90;39553 B12096.115;39749 B12096.91;38805 B12096.137;40905 B12096.157;41019 B12096.120;41094 B12096.101;41041 B12096.130;41104 B12096.144;41380 B12096.121;41437 B12096.103;41158 B12096.135;41474 B12096.145;41679 B12096.122;41784 B12096.105;41690 B12096.131;41795 B12096.106;41857 B12096.123;41897 B12096.107"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10150 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-3624199) 67108864, degreeTerms% "10150 1;10151 -1;26590 -1;27716 -1;32308 -1;32506 -1;29196 -1;29890 -1;33488 -1;33801 -1;32735 -1;35114 -1;38578 -1;38702 -1;37363 -1;37475 -1;39567 -1;39763 -1;38805 -1;40905 -1;41019 -1;41094 -1;41041 -1;41104 -1;41380 -1;41437 -1;41158 -1;41474 -1;41679 -1;41784 -1;41690 -1;41795 -1;41857 -1;41897 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10151 B12096.75;26590 B12096.138;27716 B12096.147;32308 B12096.116;32506 B12096.93;29196 B12096.128;29890 B12096.94;33488 B12096.117;33801 B12096.95;32735 B12096.134;35114 B12096.96;38578 B12096.118;38702 B12096.97;37363 B12096.129;37475 B12096.142;39567 B12096.119;39763 B12096.99;38805 B12096.137;40905 B12096.157;41019 B12096.120;41094 B12096.101;41041 B12096.130;41104 B12096.144;41380 B12096.121;41437 B12096.103;41158 B12096.135;41474 B12096.145;41679 B12096.122;41784 B12096.105;41690 B12096.131;41795 B12096.106;41857 B12096.123;41897 B12096.107"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10157 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1900509) 67108864, degreeTerms% "10157 1;10163 -1;18362 -1;20341 -1;20350 -1;21247 -1;25040 -1;28887 -1;28896 -1;31612 -1;27699 -1;29873 -1;32490 -1;33781 -1;35103 -1;37466 -1;38694 -1;39750 -1;27712 -1;32505 -1;29889 -1;33800 -1;35115 -1;38703 -1;37476 -1;39764 -1;40905 -1;41095 -1;41104 -1;41438 -1;41479 -1;41785 -1;41796 -1;41898 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10163 B12096.75;18362 B12096.76;20341 B12096.77;20350 B12096.78;21247 B12096.79;25040 B12096.80;28887 B12096.81;28896 B12096.82;31612 B12096.83;27699 B12096.154;29873 B12096.141;32490 B12096.86;33781 B12096.87;35103 B12096.88;37466 B12096.89;38694 B12096.90;39750 B12096.91;27712 B12096.147;32505 B12096.93;29889 B12096.94;33800 B12096.95;35115 B12096.96;38703 B12096.97;37476 B12096.142;39764 B12096.99;40905 B12096.146;41095 B12096.101;41104 B12096.102;41438 B12096.103;41479 B12096.145;41785 B12096.105;41796 B12096.106;41898 B12096.107"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10157 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-956301) 33554432, degreeTerms% "10157 1;10162 -1;19573 -1;20341 -1;21151 -1;21247 -1;28401 -1;28887 -1;31495 -1;31612 -1;29168 -1;29873 -1;33468 -1;33781 -1;37344 -1;37466 -1;39554 -1;39750 -1;32306 -1;32505 -1;33487 -1;33800 -1;38579 -1;38703 -1;39568 -1;39764 -1;41020 -1;41095 -1;41381 -1;41438 -1;41680 -1;41785 -1;41858 -1;41898 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10162 B12096.75;19573 B12096.108;20341 B12096.77;21151 B12096.109;21247 B12096.79;28401 B12096.110;28887 B12096.81;31495 B12096.111;31612 B12096.83;29168 B12096.112;29873 B12096.141;33468 B12096.113;33781 B12096.87;37344 B12096.114;37466 B12096.89;39554 B12096.115;39750 B12096.91;32306 B12096.116;32505 B12096.93;33487 B12096.117;33800 B12096.95;38579 B12096.118;38703 B12096.97;39568 B12096.119;39764 B12096.99;41020 B12096.120;41095 B12096.101;41381 B12096.121;41438 B12096.103;41680 B12096.122;41785 B12096.105;41858 B12096.123;41898 B12096.107"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10157 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-2106379) 67108864, degreeTerms% "10157 1;10161 -1;19601 -1;20350 -1;21151 -1;21247 -1;28410 -1;28896 -1;31495 -1;31612 -1;32290 -1;32490 -1;33468 -1;33781 -1;38568 -1;38694 -1;39554 -1;39750 -1;29194 -1;29889 -1;33487 -1;33800 -1;37365 -1;37476 -1;39568 -1;39764 -1;41040 -1;41104 -1;41381 -1;41438 -1;41691 -1;41796 -1;41858 -1;41898 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10161 B12096.75;19601 B12096.124;20350 B12096.78;21151 B12096.109;21247 B12096.79;28410 B12096.125;28896 B12096.82;31495 B12096.111;31612 B12096.83;32290 B12096.126;32490 B12096.86;33468 B12096.113;33781 B12096.87;38568 B12096.127;38694 B12096.90;39554 B12096.115;39750 B12096.91;29194 B12096.128;29889 B12096.94;33487 B12096.117;33800 B12096.95;37365 B12096.129;37476 B12096.142;39568 B12096.119;39764 B12096.99;41040 B12096.130;41104 B12096.102;41381 B12096.121;41438 B12096.103;41691 B12096.131;41796 B12096.106;41858 B12096.123;41898 B12096.107"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10157 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-190615) 16777216, degreeTerms% "10157 1;10160 -1;24264 -1;25040 -1;28401 -1;28887 -1;28410 -1;28896 -1;31495 -1;31612 -1;32752 -1;35103 -1;37344 -1;37466 -1;38568 -1;38694 -1;39554 -1;39750 -1;32756 -1;35115 -1;38579 -1;38703 -1;37365 -1;37476 -1;39568 -1;39764 -1;41173 -1;41479 -1;41680 -1;41785 -1;41691 -1;41796 -1;41858 -1;41898 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10160 B12096.75;24264 B12096.132;25040 B12096.80;28401 B12096.110;28887 B12096.81;28410 B12096.125;28896 B12096.82;31495 B12096.111;31612 B12096.83;32752 B12096.133;35103 B12096.88;37344 B12096.114;37466 B12096.89;38568 B12096.127;38694 B12096.90;39554 B12096.115;39750 B12096.91;32756 B12096.134;35115 B12096.96;38579 B12096.118;38703 B12096.97;37365 B12096.129;37476 B12096.142;39568 B12096.119;39764 B12096.99;41173 B12096.135;41479 B12096.145;41680 B12096.122;41785 B12096.105;41691 B12096.131;41796 B12096.106;41858 B12096.123;41898 B12096.107"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10157 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-347015) 33554432, degreeTerms% "10157 1;10159 -1;26550 -1;27699 -1;29168 -1;29873 -1;32290 -1;32490 -1;33468 -1;33781 -1;32752 -1;35103 -1;37344 -1;37466 -1;38568 -1;38694 -1;39554 -1;39750 -1;38800 -1;40905 -1;41020 -1;41095 -1;41040 -1;41104 -1;41381 -1;41438 -1;41173 -1;41479 -1;41680 -1;41785 -1;41691 -1;41796 -1;41858 -1;41898 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10159 B12096.75;26550 B12096.136;27699 B12096.154;29168 B12096.112;29873 B12096.141;32290 B12096.126;32490 B12096.86;33468 B12096.113;33781 B12096.87;32752 B12096.133;35103 B12096.88;37344 B12096.114;37466 B12096.89;38568 B12096.127;38694 B12096.90;39554 B12096.115;39750 B12096.91;38800 B12096.137;40905 B12096.146;41020 B12096.120;41095 B12096.101;41040 B12096.130;41104 B12096.102;41381 B12096.121;41438 B12096.103;41173 B12096.135;41479 B12096.145;41680 B12096.122;41785 B12096.105;41691 B12096.131;41796 B12096.106;41858 B12096.123;41898 B12096.107"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12240
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12256

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10157 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-867423) 67108864, degreeTerms% "10157 1;10158 -1;26557 -1;27712 -1;32306 -1;32505 -1;29194 -1;29889 -1;33487 -1;33800 -1;32756 -1;35115 -1;38579 -1;38703 -1;37365 -1;37476 -1;39568 -1;39764 -1;38800 -1;40905 -1;41020 -1;41095 -1;41040 -1;41104 -1;41381 -1;41438 -1;41173 -1;41479 -1;41680 -1;41785 -1;41691 -1;41796 -1;41858 -1;41898 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10158 B12096.75;26557 B12096.138;27712 B12096.147;32306 B12096.116;32505 B12096.93;29194 B12096.128;29889 B12096.94;33487 B12096.117;33800 B12096.95;32756 B12096.134;35115 B12096.96;38579 B12096.118;38703 B12096.97;37365 B12096.129;37476 B12096.142;39568 B12096.119;39764 B12096.99;38800 B12096.137;40905 B12096.146;41020 B12096.120;41095 B12096.101;41040 B12096.130;41104 B12096.102;41381 B12096.121;41438 B12096.103;41173 B12096.135;41479 B12096.145;41680 B12096.122;41785 B12096.105;41691 B12096.131;41796 B12096.106;41858 B12096.123;41898 B12096.107"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10164 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1322705) 67108864, degreeTerms% "10164 1;10170 -1;18363 -1;20342 -1;20346 -1;21248 -1;25038 -1;28888 -1;28892 -1;31613 -1;27700 -1;29876 -1;32493 -1;33784 -1;35101 -1;37468 -1;38696 -1;39754 -1;27714 -1;32503 -1;29887 -1;33797 -1;35113 -1;38699 -1;37472 -1;39758 -1;40906 -1;41099 -1;41102 -1;41439 -1;41475 -1;41786 -1;41793 -1;41899 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10170 B12096.75;18363 B12096.76;20342 B12096.77;20346 B12096.78;21248 B12096.79;25038 B12096.80;28888 B12096.81;28892 B12096.82;31613 B12096.83;27700 B12096.154;29876 B12096.141;32493 B12096.86;33784 B12096.87;35101 B12096.88;37468 B12096.89;38696 B12096.90;39754 B12096.91;27714 B12096.147;32503 B12096.93;29887 B12096.155;33797 B12096.95;35113 B12096.96;38699 B12096.97;37472 B12096.142;39758 B12096.99;40906 B12096.157;41099 B12096.101;41102 B12096.102;41439 B12096.103;41475 B12096.145;41786 B12096.105;41793 B12096.106;41899 B12096.107"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10164 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-338149) 16777216, degreeTerms% "10164 1;10169 -1;19597 -1;20342 -1;21152 -1;21248 -1;28402 -1;28888 -1;31496 -1;31613 -1;29181 -1;29876 -1;33471 -1;33784 -1;37346 -1;37468 -1;39558 -1;39754 -1;32304 -1;32503 -1;33484 -1;33797 -1;38575 -1;38699 -1;39562 -1;39758 -1;41024 -1;41099 -1;41382 -1;41439 -1;41681 -1;41786 -1;41859 -1;41899 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10169 B12096.75;19597 B12096.108;20342 B12096.77;21152 B12096.109;21248 B12096.79;28402 B12096.110;28888 B12096.81;31496 B12096.111;31613 B12096.83;29181 B12096.112;29876 B12096.141;33471 B12096.113;33784 B12096.87;37346 B12096.114;37468 B12096.89;39558 B12096.115;39754 B12096.91;32304 B12096.116;32503 B12096.93;33484 B12096.117;33797 B12096.95;38575 B12096.118;38699 B12096.97;39562 B12096.119;39758 B12096.99;41024 B12096.120;41099 B12096.101;41382 B12096.121;41439 B12096.103;41681 B12096.122;41786 B12096.105;41859 B12096.123;41899 B12096.107"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10164 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-819983) 33554432, degreeTerms% "10164 1;10168 -1;19566 -1;20346 -1;21152 -1;21248 -1;28406 -1;28892 -1;31496 -1;31613 -1;32293 -1;32493 -1;33471 -1;33784 -1;38570 -1;38696 -1;39558 -1;39754 -1;29154 -1;29887 -1;33484 -1;33797 -1;37359 -1;37472 -1;39562 -1;39758 -1;41036 -1;41102 -1;41382 -1;41439 -1;41688 -1;41793 -1;41859 -1;41899 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10168 B12096.75;19566 B12096.124;20346 B12096.78;21152 B12096.109;21248 B12096.79;28406 B12096.125;28892 B12096.82;31496 B12096.111;31613 B12096.83;32293 B12096.126;32493 B12096.86;33471 B12096.113;33784 B12096.87;38570 B12096.127;38696 B12096.90;39558 B12096.115;39754 B12096.91;29154 B12096.128;29887 B12096.155;33484 B12096.117;33797 B12096.95;37359 B12096.129;37472 B12096.142;39562 B12096.119;39758 B12096.99;41036 B12096.130;41102 B12096.102;41382 B12096.121;41439 B12096.103;41688 B12096.131;41793 B12096.106;41859 B12096.123;41899 B12096.107"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10164 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-937431) 67108864, degreeTerms% "10164 1;10167 -1;24249 -1;25038 -1;28402 -1;28888 -1;28406 -1;28892 -1;31496 -1;31613 -1;32731 -1;35101 -1;37346 -1;37468 -1;38570 -1;38696 -1;39558 -1;39754 -1;32726 -1;35113 -1;38575 -1;38699 -1;37359 -1;37472 -1;39562 -1;39758 -1;41159 -1;41475 -1;41681 -1;41786 -1;41688 -1;41793 -1;41859 -1;41899 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10167 B12096.75;24249 B12096.153;25038 B12096.80;28402 B12096.110;28888 B12096.81;28406 B12096.125;28892 B12096.82;31496 B12096.111;31613 B12096.83;32731 B12096.133;35101 B12096.88;37346 B12096.114;37468 B12096.89;38570 B12096.127;38696 B12096.90;39558 B12096.115;39754 B12096.91;32726 B12096.134;35113 B12096.96;38575 B12096.118;38699 B12096.97;37359 B12096.129;37472 B12096.142;39562 B12096.119;39758 B12096.99;41159 B12096.150;41475 B12096.145;41681 B12096.122;41786 B12096.105;41688 B12096.131;41793 B12096.106;41859 B12096.123;41899 B12096.107"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10164 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-141647) 16777216, degreeTerms% "10164 1;10166 -1;26551 -1;27700 -1;29181 -1;29876 -1;32293 -1;32493 -1;33471 -1;33784 -1;32731 -1;35101 -1;37346 -1;37468 -1;38570 -1;38696 -1;39558 -1;39754 -1;38806 -1;40906 -1;41024 -1;41099 -1;41036 -1;41102 -1;41382 -1;41439 -1;41159 -1;41475 -1;41681 -1;41786 -1;41688 -1;41793 -1;41859 -1;41899 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10166 B12096.75;26551 B12096.136;27700 B12096.154;29181 B12096.112;29876 B12096.141;32293 B12096.126;32493 B12096.86;33471 B12096.113;33784 B12096.87;32731 B12096.133;35101 B12096.88;37346 B12096.114;37468 B12096.89;38570 B12096.127;38696 B12096.90;39558 B12096.115;39754 B12096.91;38806 B12096.137;40906 B12096.157;41024 B12096.120;41099 B12096.101;41036 B12096.130;41102 B12096.102;41382 B12096.121;41439 B12096.103;41159 B12096.150;41475 B12096.145;41681 B12096.122;41786 B12096.105;41688 B12096.131;41793 B12096.106;41859 B12096.123;41899 B12096.107"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10164 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2978021) 67108864, degreeTerms% "10164 1;10165 -1;26588 -1;27714 -1;32304 -1;32503 -1;29154 -1;29887 -1;33484 -1;33797 -1;32726 -1;35113 -1;38575 -1;38699 -1;37359 -1;37472 -1;39562 -1;39758 -1;38806 -1;40906 -1;41024 -1;41099 -1;41036 -1;41102 -1;41382 -1;41439 -1;41159 -1;41475 -1;41681 -1;41786 -1;41688 -1;41793 -1;41859 -1;41899 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10165 B12096.75;26588 B12096.138;27714 B12096.147;32304 B12096.116;32503 B12096.93;29154 B12096.128;29887 B12096.155;33484 B12096.117;33797 B12096.95;32726 B12096.134;35113 B12096.96;38575 B12096.118;38699 B12096.97;37359 B12096.129;37472 B12096.142;39562 B12096.119;39758 B12096.99;38806 B12096.137;40906 B12096.157;41024 B12096.120;41099 B12096.101;41036 B12096.130;41102 B12096.102;41382 B12096.121;41439 B12096.103;41159 B12096.150;41475 B12096.145;41681 B12096.122;41786 B12096.105;41688 B12096.131;41793 B12096.106;41859 B12096.123;41899 B12096.107"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10171 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-80259) 16777216, degreeTerms% "10171 1;10177 -1;18364 -1;20343 -1;20347 -1;21249 -1;25041 -1;28889 -1;28894 -1;31614 -1;27696 -1;29874 -1;32491 -1;33783 -1;35102 -1;37470 -1;38697 -1;39755 -1;27715 -1;32504 -1;29888 -1;33798 -1;35116 -1;38700 -1;37473 -1;39759 -1;40904 -1;41098 -1;41103 -1;41440 -1;41477 -1;41787 -1;41794 -1;41900 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10177 B12096.75;18364 B12096.76;20343 B12096.77;20347 B12096.78;21249 B12096.79;25041 B12096.80;28889 B12096.81;28894 B12096.82;31614 B12096.83;27696 B12096.154;29874 B12096.141;32491 B12096.86;33783 B12096.87;35102 B12096.88;37470 B12096.89;38697 B12096.90;39755 B12096.91;27715 B12096.147;32504 B12096.93;29888 B12096.94;33798 B12096.95;35116 B12096.96;38700 B12096.97;37473 B12096.142;39759 B12096.99;40904 B12096.146;41098 B12096.101;41103 B12096.102;41440 B12096.103;41477 B12096.145;41787 B12096.105;41794 B12096.106;41900 B12096.107"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10171 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-69821) 8388608, degreeTerms% "10171 1;10176 -1;19598 -1;20343 -1;21154 -1;21249 -1;28403 -1;28889 -1;31498 -1;31614 -1;29179 -1;29874 -1;33470 -1;33783 -1;37348 -1;37470 -1;39559 -1;39755 -1;32305 -1;32504 -1;33485 -1;33798 -1;38576 -1;38700 -1;39563 -1;39759 -1;41023 -1;41098 -1;41383 -1;41440 -1;41682 -1;41787 -1;41860 -1;41900 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10176 B12096.75;19598 B12096.108;20343 B12096.77;21154 B12096.109;21249 B12096.79;28403 B12096.110;28889 B12096.81;31498 B12096.111;31614 B12096.83;29179 B12096.112;29874 B12096.141;33470 B12096.113;33783 B12096.87;37348 B12096.114;37470 B12096.89;39559 B12096.115;39755 B12096.91;32305 B12096.116;32504 B12096.93;33485 B12096.117;33798 B12096.95;38576 B12096.118;38700 B12096.97;39563 B12096.119;39759 B12096.99;41023 B12096.120;41098 B12096.101;41383 B12096.121;41440 B12096.103;41682 B12096.122;41787 B12096.105;41860 B12096.123;41900 B12096.107"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10171 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-892677) 67108864, degreeTerms% "10171 1;10175 -1;19574 -1;20347 -1;21154 -1;21249 -1;28408 -1;28894 -1;31498 -1;31614 -1;32291 -1;32491 -1;33470 -1;33783 -1;38571 -1;38697 -1;39559 -1;39755 -1;29171 -1;29888 -1;33485 -1;33798 -1;37361 -1;37473 -1;39563 -1;39759 -1;41037 -1;41103 -1;41383 -1;41440 -1;41689 -1;41794 -1;41860 -1;41900 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10175 B12096.75;19574 B12096.124;20347 B12096.78;21154 B12096.109;21249 B12096.79;28408 B12096.125;28894 B12096.82;31498 B12096.111;31614 B12096.83;32291 B12096.126;32491 B12096.86;33470 B12096.113;33783 B12096.87;38571 B12096.127;38697 B12096.90;39559 B12096.115;39755 B12096.91;29171 B12096.128;29888 B12096.94;33485 B12096.117;33798 B12096.95;37361 B12096.129;37473 B12096.142;39563 B12096.119;39759 B12096.99;41037 B12096.130;41103 B12096.102;41383 B12096.121;41440 B12096.103;41689 B12096.131;41794 B12096.106;41860 B12096.123;41900 B12096.107"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10171 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-616917) 33554432, degreeTerms% "10171 1;10174 -1;24265 -1;25041 -1;28403 -1;28889 -1;28408 -1;28894 -1;31498 -1;31614 -1;32747 -1;35102 -1;37348 -1;37470 -1;38571 -1;38697 -1;39559 -1;39755 -1;32770 -1;35116 -1;38576 -1;38700 -1;37361 -1;37473 -1;39563 -1;39759 -1;41171 -1;41477 -1;41682 -1;41787 -1;41689 -1;41794 -1;41860 -1;41900 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10174 B12096.75;24265 B12096.132;25041 B12096.80;28403 B12096.110;28889 B12096.81;28408 B12096.125;28894 B12096.82;31498 B12096.111;31614 B12096.83;32747 B12096.133;35102 B12096.88;37348 B12096.114;37470 B12096.89;38571 B12096.127;38697 B12096.90;39559 B12096.115;39755 B12096.91;32770 B12096.134;35116 B12096.96;38576 B12096.118;38700 B12096.97;37361 B12096.129;37473 B12096.142;39563 B12096.119;39759 B12096.99;41171 B12096.135;41477 B12096.145;41682 B12096.122;41787 B12096.105;41689 B12096.131;41794 B12096.106;41860 B12096.123;41900 B12096.107"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10171 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-206223) 33554432, degreeTerms% "10171 1;10173 -1;26543 -1;27696 -1;29179 -1;29874 -1;32291 -1;32491 -1;33470 -1;33783 -1;32747 -1;35102 -1;37348 -1;37470 -1;38571 -1;38697 -1;39559 -1;39755 -1;38797 -1;40904 -1;41023 -1;41098 -1;41037 -1;41103 -1;41383 -1;41440 -1;41171 -1;41477 -1;41682 -1;41787 -1;41689 -1;41794 -1;41860 -1;41900 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10173 B12096.75;26543 B12096.136;27696 B12096.154;29179 B12096.112;29874 B12096.141;32291 B12096.126;32491 B12096.86;33470 B12096.113;33783 B12096.87;32747 B12096.133;35102 B12096.88;37348 B12096.114;37470 B12096.89;38571 B12096.127;38697 B12096.90;39559 B12096.115;39755 B12096.91;38797 B12096.137;40904 B12096.146;41023 B12096.120;41098 B12096.101;41037 B12096.130;41103 B12096.102;41383 B12096.121;41440 B12096.103;41171 B12096.135;41477 B12096.145;41682 B12096.122;41787 B12096.105;41689 B12096.131;41794 B12096.106;41860 B12096.123;41900 B12096.107"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10171 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-717953) 67108864, degreeTerms% "10171 1;10172 -1;26589 -1;27715 -1;32305 -1;32504 -1;29171 -1;29888 -1;33485 -1;33798 -1;32770 -1;35116 -1;38576 -1;38700 -1;37361 -1;37473 -1;39563 -1;39759 -1;38797 -1;40904 -1;41023 -1;41098 -1;41037 -1;41103 -1;41383 -1;41440 -1;41171 -1;41477 -1;41682 -1;41787 -1;41689 -1;41794 -1;41860 -1;41900 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10172 B12096.75;26589 B12096.138;27715 B12096.147;32305 B12096.116;32504 B12096.93;29171 B12096.128;29888 B12096.94;33485 B12096.117;33798 B12096.95;32770 B12096.134;35116 B12096.96;38576 B12096.118;38700 B12096.97;37361 B12096.129;37473 B12096.142;39563 B12096.119;39759 B12096.99;38797 B12096.137;40904 B12096.146;41023 B12096.120;41098 B12096.101;41037 B12096.130;41103 B12096.102;41383 B12096.121;41440 B12096.103;41171 B12096.135;41477 B12096.145;41682 B12096.122;41787 B12096.105;41689 B12096.131;41794 B12096.106;41860 B12096.123;41900 B12096.107"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10178 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-896517) 33554432, degreeTerms% "10178 1;10184 -1;18368 -1;20351 -1;20359 -1;21250 -1;25046 -1;28898 -1;28913 -1;31616 -1;27717 -1;29891 -1;32508 -1;33810 -1;35125 -1;37477 -1;38704 -1;39773 -1;27725 -1;32521 -1;29902 -1;33828 -1;35129 -1;38716 -1;37491 -1;39798 -1;40907 -1;41109 -1;41119 -1;41455 -1;41483 -1;41823 -1;41830 -1;41901 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10184 B12096.75;18368 B12096.76;20351 B12096.77;20359 B12096.78;21250 B12096.79;25046 B12096.80;28898 B12096.81;28913 B12096.82;31616 B12096.83;27717 B12096.84;29891 B12096.141;32508 B12096.86;33810 B12096.87;35125 B12096.88;37477 B12096.89;38704 B12096.90;39773 B12096.91;27725 B12096.92;32521 B12096.93;29902 B12096.94;33828 B12096.95;35129 B12096.96;38716 B12096.97;37491 B12096.142;39798 B12096.99;40907 B12096.143;41109 B12096.101;41119 B12096.144;41455 B12096.103;41483 B12096.145;41823 B12096.105;41830 B12096.106;41901 B12096.107"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10178 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-390485) 33554432, degreeTerms% "10178 1;10183 -1;19560 -1;20351 -1;21155 -1;21250 -1;28412 -1;28898 -1;31500 -1;31616 -1;29148 -1;29891 -1;33497 -1;33810 -1;37366 -1;37477 -1;39577 -1;39773 -1;32328 -1;32521 -1;33515 -1;33828 -1;38600 -1;38716 -1;39602 -1;39798 -1;41049 -1;41109 -1;41398 -1;41455 -1;41718 -1;41823 -1;41861 -1;41901 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10183 B12096.75;19560 B12096.108;20351 B12096.77;21155 B12096.109;21250 B12096.79;28412 B12096.110;28898 B12096.81;31500 B12096.111;31616 B12096.83;29148 B12096.112;29891 B12096.141;33497 B12096.113;33810 B12096.87;37366 B12096.114;37477 B12096.89;39577 B12096.115;39773 B12096.91;32328 B12096.116;32521 B12096.93;33515 B12096.117;33828 B12096.95;38600 B12096.118;38716 B12096.97;39602 B12096.119;39798 B12096.99;41049 B12096.120;41109 B12096.101;41398 B12096.121;41455 B12096.103;41718 B12096.122;41823 B12096.105;41861 B12096.123;41901 B12096.107"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10178 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-382635) 16777216, degreeTerms% "10178 1;10182 -1;19602 -1;20359 -1;21155 -1;21250 -1;28427 -1;28913 -1;31500 -1;31616 -1;32310 -1;32508 -1;33497 -1;33810 -1;38582 -1;38704 -1;39577 -1;39773 -1;29202 -1;29902 -1;33515 -1;33828 -1;37388 -1;37491 -1;39602 -1;39798 -1;41069 -1;41119 -1;41398 -1;41455 -1;41725 -1;41830 -1;41861 -1;41901 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10182 B12096.75;19602 B12096.124;20359 B12096.78;21155 B12096.109;21250 B12096.79;28427 B12096.125;28913 B12096.82;31500 B12096.111;31616 B12096.83;32310 B12096.126;32508 B12096.86;33497 B12096.113;33810 B12096.87;38582 B12096.127;38704 B12096.90;39577 B12096.115;39773 B12096.91;29202 B12096.128;29902 B12096.94;33515 B12096.117;33828 B12096.95;37388 B12096.129;37491 B12096.142;39602 B12096.119;39798 B12096.99;41069 B12096.130;41119 B12096.144;41398 B12096.121;41455 B12096.103;41725 B12096.131;41830 B12096.106;41861 B12096.123;41901 B12096.107"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12256
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12272

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10178 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-603123) 67108864, degreeTerms% "10178 1;10181 -1;24243 -1;25046 -1;28412 -1;28898 -1;28427 -1;28913 -1;31500 -1;31616 -1;32719 -1;35125 -1;37366 -1;37477 -1;38582 -1;38704 -1;39577 -1;39773 -1;32729 -1;35129 -1;38600 -1;38716 -1;37388 -1;37491 -1;39602 -1;39798 -1;41156 -1;41483 -1;41718 -1;41823 -1;41725 -1;41830 -1;41861 -1;41901 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10181 B12096.75;24243 B12096.132;25046 B12096.80;28412 B12096.110;28898 B12096.81;28427 B12096.125;28913 B12096.82;31500 B12096.111;31616 B12096.83;32719 B12096.133;35125 B12096.88;37366 B12096.114;37477 B12096.89;38582 B12096.127;38704 B12096.90;39577 B12096.115;39773 B12096.91;32729 B12096.134;35129 B12096.96;38600 B12096.118;38716 B12096.97;37388 B12096.129;37491 B12096.142;39602 B12096.119;39798 B12096.99;41156 B12096.135;41483 B12096.145;41718 B12096.122;41823 B12096.105;41725 B12096.131;41830 B12096.106;41861 B12096.123;41901 B12096.107"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10178 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-450577) 33554432, degreeTerms% "10178 1;10180 -1;26591 -1;27717 -1;29148 -1;29891 -1;32310 -1;32508 -1;33497 -1;33810 -1;32719 -1;35125 -1;37366 -1;37477 -1;38582 -1;38704 -1;39577 -1;39773 -1;38830 -1;40907 -1;41049 -1;41109 -1;41069 -1;41119 -1;41398 -1;41455 -1;41156 -1;41483 -1;41718 -1;41823 -1;41725 -1;41830 -1;41861 -1;41901 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10180 B12096.75;26591 B12096.136;27717 B12096.84;29148 B12096.112;29891 B12096.141;32310 B12096.126;32508 B12096.86;33497 B12096.113;33810 B12096.87;32719 B12096.133;35125 B12096.88;37366 B12096.114;37477 B12096.89;38582 B12096.127;38704 B12096.90;39577 B12096.115;39773 B12096.91;38830 B12096.137;40907 B12096.143;41049 B12096.120;41109 B12096.101;41069 B12096.130;41119 B12096.144;41398 B12096.121;41455 B12096.103;41156 B12096.135;41483 B12096.145;41718 B12096.122;41823 B12096.105;41725 B12096.131;41830 B12096.106;41861 B12096.123;41901 B12096.107"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10178 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-718253) 33554432, degreeTerms% "10178 1;10179 -1;26596 -1;27725 -1;32328 -1;32521 -1;29202 -1;29902 -1;33515 -1;33828 -1;32729 -1;35129 -1;38600 -1;38716 -1;37388 -1;37491 -1;39602 -1;39798 -1;38830 -1;40907 -1;41049 -1;41109 -1;41069 -1;41119 -1;41398 -1;41455 -1;41156 -1;41483 -1;41718 -1;41823 -1;41725 -1;41830 -1;41861 -1;41901 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10179 B12096.75;26596 B12096.138;27725 B12096.92;32328 B12096.116;32521 B12096.93;29202 B12096.128;29902 B12096.94;33515 B12096.117;33828 B12096.95;32729 B12096.134;35129 B12096.96;38600 B12096.118;38716 B12096.97;37388 B12096.129;37491 B12096.142;39602 B12096.119;39798 B12096.99;38830 B12096.137;40907 B12096.143;41049 B12096.120;41109 B12096.101;41069 B12096.130;41119 B12096.144;41398 B12096.121;41455 B12096.103;41156 B12096.135;41483 B12096.145;41718 B12096.122;41823 B12096.105;41725 B12096.131;41830 B12096.106;41861 B12096.123;41901 B12096.107"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10185 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2286703) 67108864, degreeTerms% "10185 1;10191 -1;18369 -1;20352 -1;20360 -1;21252 -1;25049 -1;28900 -1;28914 -1;31618 -1;27718 -1;29893 -1;32509 -1;33811 -1;35128 -1;37479 -1;38705 -1;39774 -1;27721 -1;32519 -1;29901 -1;33826 -1;35131 -1;38717 -1;37493 -1;39799 -1;40908 -1;41110 -1;41120 -1;41456 -1;41488 -1;41824 -1;41831 -1;41902 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10191 B12096.75;18369 B12096.76;20352 B12096.77;20360 B12096.78;21252 B12096.79;25049 B12096.80;28900 B12096.81;28914 B12096.82;31618 B12096.83;27718 B12096.84;29893 B12096.141;32509 B12096.86;33811 B12096.87;35128 B12096.88;37479 B12096.89;38705 B12096.90;39774 B12096.91;27721 B12096.147;32519 B12096.93;29901 B12096.94;33826 B12096.95;35131 B12096.96;38717 B12096.97;37493 B12096.142;39799 B12096.99;40908 B12096.100;41110 B12096.101;41120 B12096.102;41456 B12096.103;41488 B12096.145;41824 B12096.105;41831 B12096.106;41902 B12096.107"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10185 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-5263) 8388608, degreeTerms% "10185 1;10190 -1;19561 -1;20352 -1;21157 -1;21252 -1;28414 -1;28900 -1;31502 -1;31618 -1;29150 -1;29893 -1;33498 -1;33811 -1;37368 -1;37479 -1;39578 -1;39774 -1;32323 -1;32519 -1;33513 -1;33826 -1;38601 -1;38717 -1;39603 -1;39799 -1;41050 -1;41110 -1;41399 -1;41456 -1;41719 -1;41824 -1;41862 -1;41902 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10190 B12096.75;19561 B12096.108;20352 B12096.77;21157 B12096.109;21252 B12096.79;28414 B12096.110;28900 B12096.81;31502 B12096.111;31618 B12096.83;29150 B12096.112;29893 B12096.141;33498 B12096.113;33811 B12096.87;37368 B12096.114;37479 B12096.89;39578 B12096.115;39774 B12096.91;32323 B12096.116;32519 B12096.93;33513 B12096.117;33826 B12096.95;38601 B12096.118;38717 B12096.97;39603 B12096.119;39799 B12096.99;41050 B12096.120;41110 B12096.101;41399 B12096.121;41456 B12096.103;41719 B12096.122;41824 B12096.105;41862 B12096.123;41902 B12096.107"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10185 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-617185) 33554432, degreeTerms% "10185 1;10189 -1;19603 -1;20360 -1;21157 -1;21252 -1;28428 -1;28914 -1;31502 -1;31618 -1;32311 -1;32509 -1;33498 -1;33811 -1;38583 -1;38705 -1;39578 -1;39774 -1;29199 -1;29901 -1;33513 -1;33826 -1;37390 -1;37493 -1;39603 -1;39799 -1;41068 -1;41120 -1;41399 -1;41456 -1;41726 -1;41831 -1;41862 -1;41902 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10189 B12096.75;19603 B12096.124;20360 B12096.78;21157 B12096.109;21252 B12096.79;28428 B12096.125;28914 B12096.82;31502 B12096.111;31618 B12096.83;32311 B12096.126;32509 B12096.86;33498 B12096.113;33811 B12096.87;38583 B12096.127;38705 B12096.90;39578 B12096.115;39774 B12096.91;29199 B12096.128;29901 B12096.94;33513 B12096.117;33826 B12096.95;37390 B12096.129;37493 B12096.142;39603 B12096.119;39799 B12096.99;41068 B12096.130;41120 B12096.102;41399 B12096.121;41456 B12096.103;41726 B12096.131;41831 B12096.106;41862 B12096.123;41902 B12096.107"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10185 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1160547) 33554432, degreeTerms% "10185 1;10188 -1;24250 -1;25049 -1;28414 -1;28900 -1;28428 -1;28914 -1;31502 -1;31618 -1;32728 -1;35128 -1;37368 -1;37479 -1;38583 -1;38705 -1;39578 -1;39774 -1;32732 -1;35131 -1;38601 -1;38717 -1;37390 -1;37493 -1;39603 -1;39799 -1;41165 -1;41488 -1;41719 -1;41824 -1;41726 -1;41831 -1;41862 -1;41902 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10188 B12096.75;24250 B12096.132;25049 B12096.80;28414 B12096.110;28900 B12096.81;28428 B12096.125;28914 B12096.82;31502 B12096.111;31618 B12096.83;32728 B12096.133;35128 B12096.88;37368 B12096.114;37479 B12096.89;38583 B12096.127;38705 B12096.90;39578 B12096.115;39774 B12096.91;32732 B12096.134;35131 B12096.96;38601 B12096.118;38717 B12096.97;37390 B12096.129;37493 B12096.142;39603 B12096.119;39799 B12096.99;41165 B12096.135;41488 B12096.145;41719 B12096.122;41824 B12096.105;41726 B12096.131;41831 B12096.106;41862 B12096.123;41902 B12096.107"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10185 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1835433) 67108864, degreeTerms% "10185 1;10187 -1;26592 -1;27718 -1;29150 -1;29893 -1;32311 -1;32509 -1;33498 -1;33811 -1;32728 -1;35128 -1;37368 -1;37479 -1;38583 -1;38705 -1;39578 -1;39774 -1;38815 -1;40908 -1;41050 -1;41110 -1;41068 -1;41120 -1;41399 -1;41456 -1;41165 -1;41488 -1;41719 -1;41824 -1;41726 -1;41831 -1;41862 -1;41902 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10187 B12096.75;26592 B12096.136;27718 B12096.84;29150 B12096.112;29893 B12096.141;32311 B12096.126;32509 B12096.86;33498 B12096.113;33811 B12096.87;32728 B12096.133;35128 B12096.88;37368 B12096.114;37479 B12096.89;38583 B12096.127;38705 B12096.90;39578 B12096.115;39774 B12096.91;38815 B12096.151;40908 B12096.100;41050 B12096.120;41110 B12096.101;41068 B12096.130;41120 B12096.102;41399 B12096.121;41456 B12096.103;41165 B12096.135;41488 B12096.145;41719 B12096.122;41824 B12096.105;41726 B12096.131;41831 B12096.106;41862 B12096.123;41902 B12096.107"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10185 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-720229) 33554432, degreeTerms% "10185 1;10186 -1;26560 -1;27721 -1;32323 -1;32519 -1;29199 -1;29901 -1;33513 -1;33826 -1;32732 -1;35131 -1;38601 -1;38717 -1;37390 -1;37493 -1;39603 -1;39799 -1;38815 -1;40908 -1;41050 -1;41110 -1;41068 -1;41120 -1;41399 -1;41456 -1;41165 -1;41488 -1;41719 -1;41824 -1;41726 -1;41831 -1;41862 -1;41902 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10186 B12096.75;26560 B12096.138;27721 B12096.147;32323 B12096.116;32519 B12096.93;29199 B12096.128;29901 B12096.94;33513 B12096.117;33826 B12096.95;32732 B12096.134;35131 B12096.96;38601 B12096.118;38717 B12096.97;37390 B12096.129;37493 B12096.142;39603 B12096.119;39799 B12096.99;38815 B12096.151;40908 B12096.100;41050 B12096.120;41110 B12096.101;41068 B12096.130;41120 B12096.102;41399 B12096.121;41456 B12096.103;41165 B12096.135;41488 B12096.145;41719 B12096.122;41824 B12096.105;41726 B12096.131;41831 B12096.106;41862 B12096.123;41902 B12096.107"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10192 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2038385) 67108864, degreeTerms% "10192 1;10196 -1;18370 -1;20353 -2;21253 -1;25047 -1;28901 -2;31619 -1;27721 -2;29896 -2;32511 -2;33814 -2;35126 -2;37481 -2;38707 -2;39778 -2;40908 -1;41114 -2;41457 -1;41484 -1;41825 -2;41903 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10196 B12096.139;18370 B12096.76;20353 B12096.77;20353 B12096.78;21253 B12096.79;25047 B12096.80;28901 B12096.81;28901 B12096.82;31619 B12096.83;27721 B12096.84;29896 B12096.141;32511 B12096.86;33814 B12096.87;35126 B12096.88;37481 B12096.89;38707 B12096.90;39778 B12096.91;27721 B12096.92;32511 B12096.93;29896 B12096.155;33814 B12096.95;35126 B12096.96;38707 B12096.97;37481 B12096.142;39778 B12096.99;40908 B12096.143;41114 B12096.101;41114 B12096.102;41457 B12096.103;41484 B12096.145;41825 B12096.105;41825 B12096.106;41903 B12096.107"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10192 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-490843) 33554432, degreeTerms% "10192 1;10195 -1;19567 -1;20353 -1;21158 -1;21253 -1;28415 -1;28901 -1;31503 -1;31619 -1;29157 -1;29896 -1;33501 -2;33814 -2;37370 -1;37481 -1;39582 -2;39778 -2;32314 -1;32511 -1;38585 -1;38707 -1;41054 -1;41114 -1;41400 -1;41457 -1;41720 -1;41825 -1;41863 -1;41903 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10195 B12096.139;19567 B12096.108;20353 B12096.77;21158 B12096.109;21253 B12096.79;28415 B12096.110;28901 B12096.81;31503 B12096.111;31619 B12096.83;29157 B12096.112;29896 B12096.141;33501 B12096.113;33814 B12096.87;37370 B12096.114;37481 B12096.89;39582 B12096.115;39778 B12096.91;32314 B12096.116;32511 B12096.93;33501 B12096.117;33814 B12096.95;38585 B12096.118;38707 B12096.97;39582 B12096.119;39778 B12096.99;41054 B12096.120;41114 B12096.101;41400 B12096.121;41457 B12096.103;41720 B12096.122;41825 B12096.105;41863 B12096.123;41903 B12096.107"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10192 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-490843) 33554432, degreeTerms% "10192 1;10195 -1;19567 -1;20353 -1;21158 -1;21253 -1;28415 -1;28901 -1;31503 -1;31619 -1;32314 -1;32511 -1;33501 -2;33814 -2;38585 -1;38707 -1;39582 -2;39778 -2;29157 -1;29896 -1;37370 -1;37481 -1;41054 -1;41114 -1;41400 -1;41457 -1;41720 -1;41825 -1;41863 -1;41903 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10195 B12096.139;19567 B12096.108;20353 B12096.77;21158 B12096.109;21253 B12096.79;28415 B12096.110;28901 B12096.81;31503 B12096.111;31619 B12096.83;29157 B12096.112;29896 B12096.141;33501 B12096.113;33814 B12096.87;37370 B12096.114;37481 B12096.89;39582 B12096.115;39778 B12096.91;32314 B12096.116;32511 B12096.93;33501 B12096.117;33814 B12096.95;38585 B12096.118;38707 B12096.97;39582 B12096.119;39778 B12096.99;41054 B12096.120;41114 B12096.101;41400 B12096.121;41457 B12096.103;41720 B12096.122;41825 B12096.105;41863 B12096.123;41903 B12096.107"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10192 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1140975) 67108864, degreeTerms% "10192 1;10194 -1;24244 -1;25047 -1;28415 -2;28901 -2;31503 -1;31619 -1;32720 -2;35126 -2;37370 -2;37481 -2;38585 -2;38707 -2;39582 -2;39778 -2;41157 -1;41484 -1;41720 -2;41825 -2;41863 -1;41903 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10194 B12096.139;24244 B12096.132;25047 B12096.80;28415 B12096.110;28901 B12096.81;28415 B12096.125;28901 B12096.82;31503 B12096.111;31619 B12096.83;32720 B12096.133;35126 B12096.88;37370 B12096.114;37481 B12096.89;38585 B12096.127;38707 B12096.90;39582 B12096.115;39778 B12096.91;32720 B12096.134;35126 B12096.96;38585 B12096.118;38707 B12096.97;37370 B12096.129;37481 B12096.142;39582 B12096.119;39778 B12096.99;41157 B12096.135;41484 B12096.145;41720 B12096.122;41825 B12096.105;41720 B12096.131;41825 B12096.106;41863 B12096.123;41903 B12096.107"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10192 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1208439) 67108864, degreeTerms% "10192 1;10193 -1;26593 -1;27721 -1;29157 -1;29896 -1;32314 -1;32511 -1;33501 -1;33814 -1;32720 -1;35126 -1;37370 -1;37481 -1;38585 -1;38707 -1;39582 -1;39778 -1;38831 -1;40908 -1;41054 -2;41114 -2;41400 -1;41457 -1;41157 -1;41484 -1;41720 -2;41825 -2;41863 -1;41903 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10193 B12096.139;26593 B12096.136;27721 B12096.84;29157 B12096.112;29896 B12096.141;32314 B12096.126;32511 B12096.86;33501 B12096.113;33814 B12096.87;32720 B12096.133;35126 B12096.88;37370 B12096.114;37481 B12096.89;38585 B12096.127;38707 B12096.90;39582 B12096.115;39778 B12096.91;38831 B12096.137;40908 B12096.143;41054 B12096.120;41114 B12096.101;41054 B12096.130;41114 B12096.102;41400 B12096.121;41457 B12096.103;41157 B12096.135;41484 B12096.145;41720 B12096.122;41825 B12096.105;41720 B12096.131;41825 B12096.106;41863 B12096.123;41903 B12096.107"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10192 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1208439) 67108864, degreeTerms% "10192 1;10193 -1;26593 -1;27721 -1;32314 -1;32511 -1;29157 -1;29896 -1;33501 -1;33814 -1;32720 -1;35126 -1;38585 -1;38707 -1;37370 -1;37481 -1;39582 -1;39778 -1;38831 -1;40908 -1;41054 -2;41114 -2;41400 -1;41457 -1;41157 -1;41484 -1;41720 -2;41825 -2;41863 -1;41903 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10193 B12096.139;26593 B12096.136;27721 B12096.84;29157 B12096.112;29896 B12096.141;32314 B12096.126;32511 B12096.86;33501 B12096.113;33814 B12096.87;32720 B12096.133;35126 B12096.88;37370 B12096.114;37481 B12096.89;38585 B12096.127;38707 B12096.90;39582 B12096.115;39778 B12096.91;38831 B12096.137;40908 B12096.143;41054 B12096.120;41114 B12096.101;41054 B12096.130;41114 B12096.102;41400 B12096.121;41457 B12096.103;41157 B12096.135;41484 B12096.145;41720 B12096.122;41825 B12096.105;41720 B12096.131;41825 B12096.106;41863 B12096.123;41903 B12096.107"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10197 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1873629) 33554432, degreeTerms% "10197 1;10203 -1;18371 -1;20354 -1;20357 -1;21255 -1;25050 -1;28902 -1;28910 -1;31621 -1;27719 -1;29894 -1;32510 -1;33813 -1;35127 -1;37483 -1;38708 -1;39779 -1;27724 -1;32515 -1;29899 -1;33819 -1;35133 -1;38711 -1;37486 -1;39784 -1;40910 -1;41113 -1;41118 -1;41458 -1;41486 -1;41826 -1;41828 -1;41904 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10203 B12096.75;18371 B12096.76;20354 B12096.77;20357 B12096.78;21255 B12096.79;25050 B12096.80;28902 B12096.81;28910 B12096.82;31621 B12096.83;27719 B12096.84;29894 B12096.141;32510 B12096.86;33813 B12096.87;35127 B12096.88;37483 B12096.89;38708 B12096.90;39779 B12096.91;27724 B12096.92;32515 B12096.93;29899 B12096.94;33819 B12096.95;35133 B12096.96;38711 B12096.97;37486 B12096.142;39784 B12096.99;40910 B12096.143;41113 B12096.101;41118 B12096.102;41458 B12096.103;41486 B12096.145;41826 B12096.105;41828 B12096.106;41904 B12096.107"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12272
end
