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
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayDegreeMaskMoves.Rows14976
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P023
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P043
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P049
public import ENReplay.Keys.P052
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055
public import ENReplay.Keys.P058
public import ENReplay.Keys.P059
public import ENReplay.Keys.P062
public import ENReplay.Keys.P063
public import ENReplay.Keys.P064
public import ENReplay.Keys.P065
public import ENReplay.Keys.P066
public import ENReplay.Keys.P068
public import ENReplay.Keys.P071
public import ENReplay.Keys.P072
public import ENReplay.Keys.P073
public import ENReplay.Keys.P074

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows15040

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12766 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2726373) 67108864, degreeTerms% "12766 1;12772 -1;22330 -1;23779 -1;25432 -1;32856 -1;28485 -1;33378 -1;35198 -1;39440 -1;28494 -1;33388 -1;35205 -1;39461 -1;38357 -1;39903 -1;44036 -1;44353 -1;31336 -1;44808 -1;32875 -1;44899 -1;38897 -1;45133 -1;39473 -1;45302 -1;38899 -1;45143 -1;39475 -1;45323 -1;44306 -1;45665 -1;44367 -1;45716 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12772 B14976.76;22330 B14976.77;23779 B14976.78;25432 B14976.79;32856 B14976.80;28485 B14976.81;33378 B14976.82;35198 B14976.83;39440 B14976.84;28494 B14976.85;33388 B14976.86;35205 B14976.148;39461 B14976.88;38357 B14976.89;39903 B14976.90;44036 B14976.91;44353 B14976.92;31336 B14976.93;44808 B14976.94;32875 B14976.95;44899 B14976.96;38897 B14976.97;45133 B14976.98;39473 B14976.99;45302 B14976.100;38899 B14976.101;45143 B14976.102;39475 B14976.103;45323 B14976.149;44306 B14976.105;45665 B14976.106;44367 B14976.107;45716 B14976.108"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12766 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2411205) 33554432, degreeTerms% "12766 1;12771 -1;22888 -1;23779 -1;31315 -1;32856 -1;29085 -1;33378 -1;38878 -1;39440 -1;29089 -1;33388 -1;38879 -1;39461 -1;35890 -1;39903 -1;44297 -1;44353 -1;38243 -1;44808 -1;44811 -1;44899 -1;40965 -1;45133 -1;45142 -1;45302 -1;40984 -1;45143 -1;45144 -1;45323 -1;42077 -1;45665 -1;45673 -1;45716 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12771 B14976.76;22888 B14976.109;23779 B14976.78;31315 B14976.110;32856 B14976.80;29085 B14976.111;33378 B14976.82;38878 B14976.112;39440 B14976.84;29089 B14976.113;33388 B14976.86;38879 B14976.150;39461 B14976.88;35890 B14976.115;39903 B14976.90;44297 B14976.116;44353 B14976.92;38243 B14976.117;44808 B14976.94;44811 B14976.151;44899 B14976.96;40965 B14976.119;45133 B14976.98;45142 B14976.120;45302 B14976.100;40984 B14976.121;45143 B14976.102;45144 B14976.122;45323 B14976.149;42077 B14976.123;45665 B14976.106;45673 B14976.124;45716 B14976.108"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12766 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-6140065) 67108864, degreeTerms% "12766 1;12770 -1;22339 -1;25432 -1;31315 -1;32856 -1;28499 -1;35198 -1;38878 -1;39440 -1;28504 -1;35205 -1;38879 -1;39461 -1;38375 -1;44036 -1;44297 -1;44353 -1;23789 -1;32875 -1;44811 -1;44899 -1;33408 -1;39473 -1;45142 -1;45302 -1;33411 -1;39475 -1;45144 -1;45323 -1;39933 -1;44367 -1;45673 -1;45716 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12770 B14976.76;22339 B14976.125;25432 B14976.79;31315 B14976.110;32856 B14976.80;28499 B14976.126;35198 B14976.83;38878 B14976.112;39440 B14976.84;28504 B14976.127;35205 B14976.148;38879 B14976.150;39461 B14976.88;38375 B14976.128;44036 B14976.91;44297 B14976.116;44353 B14976.92;23789 B14976.129;32875 B14976.95;44811 B14976.151;44899 B14976.96;33408 B14976.130;39473 B14976.99;45142 B14976.120;45302 B14976.100;33411 B14976.131;39475 B14976.103;45144 B14976.122;45323 B14976.149;39933 B14976.132;44367 B14976.107;45673 B14976.124;45716 B14976.108"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12766 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-107399) 1048576, degreeTerms% "12766 1;12769 -1;25674 -1;28485 -1;29085 -1;33378 -1;28499 -1;35198 -1;38878 -1;39440 -1;29689 -1;38357 -1;35890 -1;39903 -1;38375 -1;44036 -1;44297 -1;44353 -1;29125 -1;38897 -1;40965 -1;45133 -1;33408 -1;39473 -1;45142 -1;45302 -1;35907 -1;44306 -1;42077 -1;45665 -1;39933 -1;44367 -1;45673 -1;45716 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12769 B14976.76;25674 B14976.133;28485 B14976.81;29085 B14976.111;33378 B14976.82;28499 B14976.126;35198 B14976.83;38878 B14976.112;39440 B14976.84;29689 B14976.134;38357 B14976.89;35890 B14976.115;39903 B14976.90;38375 B14976.128;44036 B14976.91;44297 B14976.116;44353 B14976.92;29125 B14976.135;38897 B14976.97;40965 B14976.119;45133 B14976.98;33408 B14976.130;39473 B14976.99;45142 B14976.120;45302 B14976.100;35907 B14976.136;44306 B14976.105;42077 B14976.123;45665 B14976.106;39933 B14976.132;44367 B14976.107;45673 B14976.124;45716 B14976.108"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12766 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-6629043) 67108864, degreeTerms% "12766 1;12768 -1;25688 -1;28494 -1;29089 -1;33388 -1;28504 -1;35205 -1;38879 -1;39461 -1;29689 -1;38357 -1;35890 -1;39903 -1;38375 -1;44036 -1;44297 -1;44353 -1;29135 -1;38899 -1;40984 -1;45143 -1;33411 -1;39475 -1;45144 -1;45323 -1;35907 -1;44306 -1;42077 -1;45665 -1;39933 -1;44367 -1;45673 -1;45716 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12768 B14976.76;25688 B14976.137;28494 B14976.85;29089 B14976.113;33388 B14976.86;28504 B14976.127;35205 B14976.148;38879 B14976.150;39461 B14976.88;29689 B14976.134;38357 B14976.89;35890 B14976.115;39903 B14976.90;38375 B14976.128;44036 B14976.91;44297 B14976.116;44353 B14976.92;29135 B14976.138;38899 B14976.101;40984 B14976.121;45143 B14976.102;33411 B14976.131;39475 B14976.103;45144 B14976.122;45323 B14976.149;35907 B14976.136;44306 B14976.105;42077 B14976.123;45665 B14976.106;39933 B14976.132;44367 B14976.107;45673 B14976.124;45716 B14976.108"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12766 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-5767347) 67108864, degreeTerms% "12766 1;12767 -1;22911 -1;31336 -1;38243 -1;44808 -1;23789 -1;32875 -1;44811 -1;44899 -1;29125 -1;38897 -1;40965 -1;45133 -1;33408 -1;39473 -1;45142 -1;45302 -1;29135 -1;38899 -1;40984 -1;45143 -1;33411 -1;39475 -1;45144 -1;45323 -1;35907 -1;44306 -1;42077 -1;45665 -1;39933 -1;44367 -1;45673 -1;45716 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12767 B14976.76;22911 B14976.139;31336 B14976.93;38243 B14976.117;44808 B14976.94;23789 B14976.129;32875 B14976.95;44811 B14976.151;44899 B14976.96;29125 B14976.135;38897 B14976.97;40965 B14976.119;45133 B14976.98;33408 B14976.130;39473 B14976.99;45142 B14976.120;45302 B14976.100;29135 B14976.138;38899 B14976.101;40984 B14976.121;45143 B14976.102;33411 B14976.131;39475 B14976.103;45144 B14976.122;45323 B14976.149;35907 B14976.136;44306 B14976.105;42077 B14976.123;45665 B14976.106;39933 B14976.132;44367 B14976.107;45673 B14976.124;45716 B14976.108"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12773 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-767369) 67108864, degreeTerms% "12773 1;12779 -1;22331 -1;23780 -1;25436 -1;32858 -1;28486 -1;33380 -1;35201 -1;39442 -1;28495 -1;33390 -1;35214 -1;39463 -1;38358 -1;39910 -1;44037 -1;44354 -1;31320 -1;44811 -1;32890 -1;44904 -1;38897 -1;45139 -1;39494 -1;45308 -1;38900 -1;45144 -1;39496 -1;45335 -1;44306 -1;45666 -1;44385 -1;45717 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12779 B14976.76;22331 B14976.77;23780 B14976.78;25436 B14976.79;32858 B14976.80;28486 B14976.81;33380 B14976.82;35201 B14976.83;39442 B14976.84;28495 B14976.85;33390 B14976.86;35214 B14976.87;39463 B14976.88;38358 B14976.89;39910 B14976.90;44037 B14976.91;44354 B14976.92;31320 B14976.93;44811 B14976.94;32890 B14976.95;44904 B14976.96;38897 B14976.143;45139 B14976.98;39494 B14976.99;45308 B14976.100;38900 B14976.144;45144 B14976.102;39496 B14976.103;45335 B14976.104;44306 B14976.145;45666 B14976.106;44385 B14976.107;45717 B14976.108"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12773 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-5855209) 67108864, degreeTerms% "12773 1;12778 -1;22894 -1;23780 -1;31322 -1;32858 -1;29094 -1;33380 -1;38880 -1;39442 -1;29098 -1;33390 -1;38889 -1;39463 -1;35884 -1;39910 -1;44298 -1;44354 -1;38237 -1;44811 -1;44817 -1;44904 -1;40964 -1;45139 -1;45157 -1;45308 -1;40979 -1;45144 -1;45166 -1;45335 -1;42075 -1;45666 -1;45680 -1;45717 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12778 B14976.76;22894 B14976.109;23780 B14976.78;31322 B14976.110;32858 B14976.80;29094 B14976.111;33380 B14976.82;38880 B14976.112;39442 B14976.84;29098 B14976.113;33390 B14976.86;38889 B14976.114;39463 B14976.88;35884 B14976.115;39910 B14976.90;44298 B14976.116;44354 B14976.92;38237 B14976.117;44811 B14976.94;44817 B14976.118;44904 B14976.96;40964 B14976.119;45139 B14976.98;45157 B14976.120;45308 B14976.100;40979 B14976.121;45144 B14976.102;45166 B14976.122;45335 B14976.104;42075 B14976.123;45666 B14976.106;45680 B14976.124;45717 B14976.108"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12773 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (433245) 33554432, degreeTerms% "12773 1;12777 -1;22351 -1;25436 -1;31322 -1;32858 -1;28516 -1;35201 -1;38880 -1;39442 -1;28531 -1;35214 -1;38889 -1;39463 -1;38384 -1;44037 -1;44298 -1;44354 -1;23797 -1;32890 -1;44817 -1;44904 -1;33426 -1;39494 -1;45157 -1;45308 -1;33429 -1;39496 -1;45166 -1;45335 -1;39915 -1;44385 -1;45680 -1;45717 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12777 B14976.76;22351 B14976.125;25436 B14976.79;31322 B14976.110;32858 B14976.80;28516 B14976.126;35201 B14976.83;38880 B14976.112;39442 B14976.84;28531 B14976.127;35214 B14976.87;38889 B14976.114;39463 B14976.88;38384 B14976.128;44037 B14976.91;44298 B14976.116;44354 B14976.92;23797 B14976.129;32890 B14976.95;44817 B14976.118;44904 B14976.96;33426 B14976.130;39494 B14976.99;45157 B14976.120;45308 B14976.100;33429 B14976.131;39496 B14976.103;45166 B14976.122;45335 B14976.104;39915 B14976.132;44385 B14976.107;45680 B14976.124;45717 B14976.108"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12773 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-7078279) 67108864, degreeTerms% "12773 1;12776 -1;25675 -1;28486 -1;29094 -1;33380 -1;28516 -1;35201 -1;38880 -1;39442 -1;29688 -1;38358 -1;35884 -1;39910 -1;38384 -1;44037 -1;44298 -1;44354 -1;29096 -1;38897 -1;40964 -1;45139 -1;33426 -1;39494 -1;45157 -1;45308 -1;35885 -1;44306 -1;42075 -1;45666 -1;39915 -1;44385 -1;45680 -1;45717 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12776 B14976.76;25675 B14976.133;28486 B14976.81;29094 B14976.111;33380 B14976.82;28516 B14976.126;35201 B14976.83;38880 B14976.112;39442 B14976.84;29688 B14976.134;38358 B14976.89;35884 B14976.115;39910 B14976.90;38384 B14976.128;44037 B14976.91;44298 B14976.116;44354 B14976.92;29096 B14976.135;38897 B14976.143;40964 B14976.119;45139 B14976.98;33426 B14976.130;39494 B14976.99;45157 B14976.120;45308 B14976.100;35885 B14976.136;44306 B14976.145;42075 B14976.123;45666 B14976.106;39915 B14976.132;44385 B14976.107;45680 B14976.124;45717 B14976.108"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12773 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-9560411) 67108864, degreeTerms% "12773 1;12775 -1;25689 -1;28495 -1;29098 -1;33390 -1;28531 -1;35214 -1;38889 -1;39463 -1;29688 -1;38358 -1;35884 -1;39910 -1;38384 -1;44037 -1;44298 -1;44354 -1;29100 -1;38900 -1;40979 -1;45144 -1;33429 -1;39496 -1;45166 -1;45335 -1;35885 -1;44306 -1;42075 -1;45666 -1;39915 -1;44385 -1;45680 -1;45717 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12775 B14976.76;25689 B14976.137;28495 B14976.85;29098 B14976.113;33390 B14976.86;28531 B14976.127;35214 B14976.87;38889 B14976.114;39463 B14976.88;29688 B14976.134;38358 B14976.89;35884 B14976.115;39910 B14976.90;38384 B14976.128;44037 B14976.91;44298 B14976.116;44354 B14976.92;29100 B14976.138;38900 B14976.144;40979 B14976.121;45144 B14976.102;33429 B14976.131;39496 B14976.103;45166 B14976.122;45335 B14976.104;35885 B14976.136;44306 B14976.145;42075 B14976.123;45666 B14976.106;39915 B14976.132;44385 B14976.107;45680 B14976.124;45717 B14976.108"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12773 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-7932611) 67108864, degreeTerms% "12773 1;12774 -1;22897 -1;31320 -1;38237 -1;44811 -1;23797 -1;32890 -1;44817 -1;44904 -1;29096 -1;38897 -1;40964 -1;45139 -1;33426 -1;39494 -1;45157 -1;45308 -1;29100 -1;38900 -1;40979 -1;45144 -1;33429 -1;39496 -1;45166 -1;45335 -1;35885 -1;44306 -1;42075 -1;45666 -1;39915 -1;44385 -1;45680 -1;45717 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12774 B14976.76;22897 B14976.139;31320 B14976.93;38237 B14976.117;44811 B14976.94;23797 B14976.129;32890 B14976.95;44817 B14976.118;44904 B14976.96;29096 B14976.135;38897 B14976.143;40964 B14976.119;45139 B14976.98;33426 B14976.130;39494 B14976.99;45157 B14976.120;45308 B14976.100;29100 B14976.138;38900 B14976.144;40979 B14976.121;45144 B14976.102;33429 B14976.131;39496 B14976.103;45166 B14976.122;45335 B14976.104;35885 B14976.136;44306 B14976.145;42075 B14976.123;45666 B14976.106;39915 B14976.132;44385 B14976.107;45680 B14976.124;45717 B14976.108"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12780 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-65693) 2097152, degreeTerms% "12780 1;12784 -1;22332 -1;23781 -1;25433 -1;32859 -2;28482 -1;33381 -1;35197 -1;39443 -2;28496 -1;33394 -1;35210 -1;39466 -2;38360 -1;39922 -1;44038 -1;44358 -2;31334 -1;44807 -1;44897 -1;38881 -1;45132 -1;45300 -1;38892 -1;45149 -1;45330 -1;44300 -1;45667 -1;45718 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12784 B14976.152;22332 B14976.77;23781 B14976.78;25433 B14976.79;32859 B14976.80;28482 B14976.81;33381 B14976.82;35197 B14976.83;39443 B14976.84;28496 B14976.85;33394 B14976.86;35210 B14976.87;39466 B14976.88;38360 B14976.89;39922 B14976.90;44038 B14976.91;44358 B14976.92;31334 B14976.93;44807 B14976.94;32859 B14976.95;44897 B14976.96;38881 B14976.97;45132 B14976.98;39443 B14976.99;45300 B14976.100;38892 B14976.101;45149 B14976.102;39466 B14976.103;45330 B14976.104;44300 B14976.105;45667 B14976.106;44358 B14976.107;45718 B14976.108"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12780 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-2397717) 67108864, degreeTerms% "12780 1;12781 -1;22907 -1;23781 -1;31334 -1;32859 -1;29111 -1;33381 -1;38881 -1;39443 -1;29133 -1;33394 -1;38892 -1;39466 -1;35899 -1;39922 -1;44300 -1;44358 -1;38253 -1;44807 -2;44897 -1;40962 -1;45132 -2;45300 -1;40991 -1;45149 -2;45330 -1;42072 -1;45667 -2;45718 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12781 B14976.152;22907 B14976.109;23781 B14976.78;31334 B14976.110;32859 B14976.80;29111 B14976.111;33381 B14976.82;38881 B14976.112;39443 B14976.84;29133 B14976.113;33394 B14976.86;38892 B14976.114;39466 B14976.88;35899 B14976.115;39922 B14976.90;44300 B14976.116;44358 B14976.92;38253 B14976.117;44807 B14976.94;44807 B14976.118;44897 B14976.96;40962 B14976.119;45132 B14976.98;45132 B14976.120;45300 B14976.100;40991 B14976.121;45149 B14976.102;45149 B14976.153;45330 B14976.104;42072 B14976.123;45667 B14976.106;45667 B14976.124;45718 B14976.108"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12780 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-65693) 2097152, degreeTerms% "12780 1;12784 -1;22332 -1;25433 -1;31334 -1;32859 -2;28482 -1;35197 -1;38881 -1;39443 -2;28496 -1;35210 -1;38892 -1;39466 -2;38360 -1;44038 -1;44300 -1;44358 -2;23781 -1;44807 -1;44897 -1;33381 -1;45132 -1;45300 -1;33394 -1;45149 -1;45330 -1;39922 -1;45667 -1;45718 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12784 B14976.152;22332 B14976.77;23781 B14976.78;25433 B14976.79;32859 B14976.80;28482 B14976.81;33381 B14976.82;35197 B14976.83;39443 B14976.84;28496 B14976.85;33394 B14976.86;35210 B14976.87;39466 B14976.88;38360 B14976.89;39922 B14976.90;44038 B14976.91;44358 B14976.92;31334 B14976.93;44807 B14976.94;32859 B14976.95;44897 B14976.96;38881 B14976.97;45132 B14976.98;39443 B14976.99;45300 B14976.100;38892 B14976.101;45149 B14976.102;39466 B14976.103;45330 B14976.104;44300 B14976.105;45667 B14976.106;44358 B14976.107;45718 B14976.108"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12780 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-186527) 4194304, degreeTerms% "12780 1;12783 -1;25669 -1;28482 -2;29111 -2;33381 -2;35197 -1;38881 -2;39443 -2;29683 -1;38360 -2;35899 -2;39922 -2;44038 -1;44300 -2;44358 -2;40962 -1;45132 -2;45300 -1;42072 -1;45667 -2;45718 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12783 B14976.76;25669 B14976.133;28482 B14976.81;29111 B14976.111;33381 B14976.82;28482 B14976.126;35197 B14976.83;38881 B14976.112;39443 B14976.84;29683 B14976.134;38360 B14976.89;35899 B14976.115;39922 B14976.90;38360 B14976.128;44038 B14976.91;44300 B14976.116;44358 B14976.92;29111 B14976.135;38881 B14976.97;40962 B14976.119;45132 B14976.98;33381 B14976.130;39443 B14976.99;45132 B14976.120;45300 B14976.100;35899 B14976.136;44300 B14976.105;42072 B14976.123;45667 B14976.106;39922 B14976.132;44358 B14976.107;45667 B14976.124;45718 B14976.108"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex3 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows15040
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15056

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12780 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2897327) 67108864, degreeTerms% "12780 1;12782 -1;25690 -1;28496 -2;29133 -2;33394 -2;35210 -1;38892 -2;39466 -2;29683 -1;38360 -2;35899 -2;39922 -2;44038 -1;44300 -2;44358 -2;40991 -1;45149 -2;45330 -1;42072 -1;45667 -2;45718 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12782 B14976.76;25690 B14976.137;28496 B14976.85;29133 B14976.113;33394 B14976.86;28496 B14976.127;35210 B14976.87;38892 B14976.114;39466 B14976.88;29683 B14976.134;38360 B14976.89;35899 B14976.115;39922 B14976.90;38360 B14976.128;44038 B14976.91;44300 B14976.116;44358 B14976.92;29133 B14976.138;38892 B14976.101;40991 B14976.121;45149 B14976.102;33394 B14976.131;39466 B14976.103;45149 B14976.153;45330 B14976.104;35899 B14976.136;44300 B14976.105;42072 B14976.123;45667 B14976.106;39922 B14976.132;44358 B14976.107;45667 B14976.124;45718 B14976.108"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12780 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2397717) 67108864, degreeTerms% "12780 1;12781 -1;22907 -1;31334 -1;38253 -1;44807 -2;23781 -1;32859 -1;44897 -1;29111 -1;38881 -1;40962 -1;45132 -2;33381 -1;39443 -1;45300 -1;29133 -1;38892 -1;40991 -1;45149 -2;33394 -1;39466 -1;45330 -1;35899 -1;44300 -1;42072 -1;45667 -2;39922 -1;44358 -1;45718 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12781 B14976.152;22907 B14976.109;23781 B14976.78;31334 B14976.110;32859 B14976.80;29111 B14976.111;33381 B14976.82;38881 B14976.112;39443 B14976.84;29133 B14976.113;33394 B14976.86;38892 B14976.114;39466 B14976.88;35899 B14976.115;39922 B14976.90;44300 B14976.116;44358 B14976.92;38253 B14976.117;44807 B14976.94;44807 B14976.118;44897 B14976.96;40962 B14976.119;45132 B14976.98;45132 B14976.120;45300 B14976.100;40991 B14976.121;45149 B14976.102;45149 B14976.153;45330 B14976.104;42072 B14976.123;45667 B14976.106;45667 B14976.124;45718 B14976.108"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12785 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-6328227) 67108864, degreeTerms% "12785 1;12788 -1;22333 -1;23782 -1;25434 -1;32860 -2;28487 -1;33384 -1;35199 -2;39445 -2;28491 -1;33391 -1;39464 -2;38362 -1;39924 -1;44039 -1;44359 -2;31335 -1;44809 -1;44900 -1;38890 -1;45134 -1;45303 -2;38883 -1;45147 -1;44301 -1;45668 -1;45719 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12788 B14976.154;22333 B14976.77;23782 B14976.78;25434 B14976.79;32860 B14976.80;28487 B14976.81;33384 B14976.82;35199 B14976.83;39445 B14976.84;28491 B14976.85;33391 B14976.86;35199 B14976.148;39464 B14976.88;38362 B14976.89;39924 B14976.90;44039 B14976.91;44359 B14976.92;31335 B14976.93;44809 B14976.94;32860 B14976.155;44900 B14976.96;38890 B14976.97;45134 B14976.98;39464 B14976.99;45303 B14976.100;38883 B14976.101;45147 B14976.102;39445 B14976.103;45303 B14976.149;44301 B14976.156;45668 B14976.106;44359 B14976.157;45719 B14976.108"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12785 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1298801) 8388608, degreeTerms% "12785 1;12786 -1;22908 -1;23782 -1;31335 -1;32860 -1;29115 -1;33384 -1;38883 -1;39445 -1;29124 -1;33391 -1;38890 -1;39464 -1;35901 -1;39924 -1;44301 -1;44359 -1;38255 -1;44809 -2;44900 -1;40970 -2;45134 -2;45147 -2;45303 -2;42074 -1;45668 -2;45719 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12786 B14976.154;22908 B14976.109;23782 B14976.78;31335 B14976.158;32860 B14976.80;29115 B14976.111;33384 B14976.82;38883 B14976.112;39445 B14976.84;29124 B14976.113;33391 B14976.86;38890 B14976.114;39464 B14976.88;35901 B14976.115;39924 B14976.90;44301 B14976.116;44359 B14976.92;38255 B14976.117;44809 B14976.94;44809 B14976.159;44900 B14976.96;40970 B14976.119;45134 B14976.98;45147 B14976.160;45303 B14976.100;40970 B14976.147;45147 B14976.102;45134 B14976.122;45303 B14976.149;42074 B14976.123;45668 B14976.106;45668 B14976.161;45719 B14976.108"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12785 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-6328227) 67108864, degreeTerms% "12785 1;12788 -1;22333 -1;25434 -1;31335 -1;32860 -2;28491 -1;35199 -2;38883 -1;39445 -2;28487 -1;38890 -1;39464 -2;38362 -1;44039 -1;44301 -1;44359 -2;23782 -1;44809 -1;44900 -1;33391 -1;45147 -1;45303 -2;33384 -1;45134 -1;39924 -1;45668 -1;45719 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12788 B14976.154;22333 B14976.77;23782 B14976.78;25434 B14976.79;32860 B14976.80;28487 B14976.81;33384 B14976.82;35199 B14976.83;39445 B14976.84;28491 B14976.85;33391 B14976.86;35199 B14976.148;39464 B14976.88;38362 B14976.89;39924 B14976.90;44039 B14976.91;44359 B14976.92;31335 B14976.93;44809 B14976.94;32860 B14976.155;44900 B14976.96;38890 B14976.97;45134 B14976.98;39464 B14976.99;45303 B14976.100;38883 B14976.101;45147 B14976.102;39445 B14976.103;45303 B14976.149;44301 B14976.156;45668 B14976.106;44359 B14976.157;45719 B14976.108"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12785 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2004129) 67108864, degreeTerms% "12785 1;12787 -1;25676 -1;28487 -1;29115 -1;33384 -1;28491 -1;35199 -1;38883 -1;39445 -1;29686 -1;38362 -2;35901 -2;39924 -2;44039 -1;44301 -2;44359 -2;29124 -1;38890 -1;40970 -1;45134 -1;33391 -1;39464 -1;45147 -1;45303 -1;42074 -1;45668 -2;45719 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12787 B14976.154;25676 B14976.133;28487 B14976.81;29115 B14976.111;33384 B14976.82;28491 B14976.126;35199 B14976.83;38883 B14976.112;39445 B14976.84;29686 B14976.134;38362 B14976.89;35901 B14976.115;39924 B14976.90;38362 B14976.162;44039 B14976.91;44301 B14976.116;44359 B14976.92;29124 B14976.135;38890 B14976.97;40970 B14976.119;45134 B14976.98;33391 B14976.130;39464 B14976.99;45147 B14976.160;45303 B14976.100;35901 B14976.163;44301 B14976.156;42074 B14976.123;45668 B14976.106;39924 B14976.164;44359 B14976.157;45668 B14976.161;45719 B14976.108"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12785 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2004129) 67108864, degreeTerms% "12785 1;12787 -1;25676 -1;28491 -1;29124 -1;33391 -1;28487 -1;35199 -1;38890 -1;39464 -1;29686 -1;38362 -2;35901 -2;39924 -2;44039 -1;44301 -2;44359 -2;29115 -1;38883 -1;40970 -1;45147 -1;33384 -1;39445 -1;45134 -1;45303 -1;42074 -1;45668 -2;45719 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12787 B14976.154;25676 B14976.133;28487 B14976.81;29115 B14976.111;33384 B14976.82;28491 B14976.126;35199 B14976.83;38883 B14976.112;39445 B14976.84;29686 B14976.134;38362 B14976.89;35901 B14976.115;39924 B14976.90;38362 B14976.162;44039 B14976.91;44301 B14976.116;44359 B14976.92;29124 B14976.135;38890 B14976.97;40970 B14976.119;45134 B14976.98;33391 B14976.130;39464 B14976.99;45147 B14976.160;45303 B14976.100;35901 B14976.163;44301 B14976.156;42074 B14976.123;45668 B14976.106;39924 B14976.164;44359 B14976.157;45668 B14976.161;45719 B14976.108"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12785 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1298801) 8388608, degreeTerms% "12785 1;12786 -1;22908 -1;31335 -1;38255 -1;44809 -2;23782 -1;32860 -1;44900 -1;29124 -1;38890 -1;40970 -2;45134 -2;33391 -1;39464 -1;45147 -2;45303 -2;29115 -1;38883 -1;33384 -1;39445 -1;35901 -1;44301 -1;42074 -1;45668 -2;39924 -1;44359 -1;45719 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12786 B14976.154;22908 B14976.109;23782 B14976.78;31335 B14976.158;32860 B14976.80;29115 B14976.111;33384 B14976.82;38883 B14976.112;39445 B14976.84;29124 B14976.113;33391 B14976.86;38890 B14976.114;39464 B14976.88;35901 B14976.115;39924 B14976.90;44301 B14976.116;44359 B14976.92;38255 B14976.117;44809 B14976.94;44809 B14976.159;44900 B14976.96;40970 B14976.119;45134 B14976.98;45147 B14976.160;45303 B14976.100;40970 B14976.147;45147 B14976.102;45134 B14976.122;45303 B14976.149;42074 B14976.123;45668 B14976.106;45668 B14976.161;45719 B14976.108"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12789 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-416495) 33554432, degreeTerms% "12789 1;12795 -1;22334 -1;23783 -1;25437 -1;32862 -1;28483 -1;33382 -1;35200 -1;39447 -1;28492 -1;33392 -1;35212 -1;39468 -1;38359 -1;39920 -1;44040 -1;44360 -1;31337 -1;44810 -1;32896 -1;44901 -1;38903 -1;45136 -1;39503 -1;45305 -1;38907 -1;45148 -1;39510 -1;45332 -1;44309 -1;45669 -1;44398 -1;45720 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12795 B14976.76;22334 B14976.77;23783 B14976.78;25437 B14976.79;32862 B14976.80;28483 B14976.81;33382 B14976.82;35200 B14976.83;39447 B14976.84;28492 B14976.85;33392 B14976.86;35212 B14976.87;39468 B14976.88;38359 B14976.89;39920 B14976.90;44040 B14976.91;44360 B14976.92;31337 B14976.93;44810 B14976.94;32896 B14976.95;44901 B14976.96;38903 B14976.143;45136 B14976.98;39503 B14976.99;45305 B14976.100;38907 B14976.144;45148 B14976.102;39510 B14976.103;45332 B14976.104;44309 B14976.145;45669 B14976.106;44398 B14976.107;45720 B14976.108"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12789 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-51117) 8388608, degreeTerms% "12789 1;12794 -1;22906 -1;23783 -1;31345 -1;32862 -1;29110 -1;33382 -1;38885 -1;39447 -1;29119 -1;33392 -1;38894 -1;39468 -1;35895 -1;39920 -1;44302 -1;44360 -1;38251 -1;44810 -1;44816 -1;44901 -1;40955 -1;45136 -1;45154 -1;45305 -1;40960 -1;45148 -1;45164 -1;45332 -1;42060 -1;45669 -1;45684 -1;45720 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12794 B14976.76;22906 B14976.109;23783 B14976.78;31345 B14976.110;32862 B14976.80;29110 B14976.111;33382 B14976.82;38885 B14976.112;39447 B14976.84;29119 B14976.113;33392 B14976.86;38894 B14976.114;39468 B14976.88;35895 B14976.115;39920 B14976.90;44302 B14976.116;44360 B14976.92;38251 B14976.117;44810 B14976.94;44816 B14976.118;44901 B14976.96;40955 B14976.119;45136 B14976.98;45154 B14976.120;45305 B14976.100;40960 B14976.121;45148 B14976.102;45164 B14976.122;45332 B14976.104;42060 B14976.123;45669 B14976.106;45684 B14976.124;45720 B14976.108"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12789 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-295897) 16777216, degreeTerms% "12789 1;12793 -1;22355 -1;25437 -1;31345 -1;32862 -1;28513 -1;35200 -1;38885 -1;39447 -1;28522 -1;35212 -1;38894 -1;39468 -1;38387 -1;44040 -1;44302 -1;44360 -1;23801 -1;32896 -1;44816 -1;44901 -1;33431 -1;39503 -1;45154 -1;45305 -1;33436 -1;39510 -1;45164 -1;45332 -1;39936 -1;44398 -1;45684 -1;45720 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12793 B14976.76;22355 B14976.125;25437 B14976.79;31345 B14976.110;32862 B14976.80;28513 B14976.126;35200 B14976.83;38885 B14976.112;39447 B14976.84;28522 B14976.127;35212 B14976.87;38894 B14976.114;39468 B14976.88;38387 B14976.128;44040 B14976.91;44302 B14976.116;44360 B14976.92;23801 B14976.129;32896 B14976.95;44816 B14976.118;44901 B14976.96;33431 B14976.130;39503 B14976.99;45154 B14976.120;45305 B14976.100;33436 B14976.131;39510 B14976.103;45164 B14976.122;45332 B14976.104;39936 B14976.132;44398 B14976.107;45684 B14976.124;45720 B14976.108"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12789 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1202183) 67108864, degreeTerms% "12789 1;12792 -1;25670 -1;28483 -1;29110 -1;33382 -1;28513 -1;35200 -1;38885 -1;39447 -1;29678 -1;38359 -1;35895 -1;39920 -1;38387 -1;44040 -1;44302 -1;44360 -1;29117 -1;38903 -1;40955 -1;45136 -1;33431 -1;39503 -1;45154 -1;45305 -1;35896 -1;44309 -1;42060 -1;45669 -1;39936 -1;44398 -1;45684 -1;45720 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12792 B14976.76;25670 B14976.133;28483 B14976.81;29110 B14976.111;33382 B14976.82;28513 B14976.126;35200 B14976.83;38885 B14976.112;39447 B14976.84;29678 B14976.134;38359 B14976.89;35895 B14976.115;39920 B14976.90;38387 B14976.128;44040 B14976.91;44302 B14976.116;44360 B14976.92;29117 B14976.135;38903 B14976.143;40955 B14976.119;45136 B14976.98;33431 B14976.130;39503 B14976.99;45154 B14976.120;45305 B14976.100;35896 B14976.136;44309 B14976.145;42060 B14976.123;45669 B14976.106;39936 B14976.132;44398 B14976.107;45684 B14976.124;45720 B14976.108"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12789 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1112331) 67108864, degreeTerms% "12789 1;12791 -1;25679 -1;28492 -1;29119 -1;33392 -1;28522 -1;35212 -1;38894 -1;39468 -1;29678 -1;38359 -1;35895 -1;39920 -1;38387 -1;44040 -1;44302 -1;44360 -1;29121 -1;38907 -1;40960 -1;45148 -1;33436 -1;39510 -1;45164 -1;45332 -1;35896 -1;44309 -1;42060 -1;45669 -1;39936 -1;44398 -1;45684 -1;45720 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12791 B14976.76;25679 B14976.137;28492 B14976.85;29119 B14976.113;33392 B14976.86;28522 B14976.127;35212 B14976.87;38894 B14976.114;39468 B14976.88;29678 B14976.134;38359 B14976.89;35895 B14976.115;39920 B14976.90;38387 B14976.128;44040 B14976.91;44302 B14976.116;44360 B14976.92;29121 B14976.138;38907 B14976.144;40960 B14976.121;45148 B14976.102;33436 B14976.131;39510 B14976.103;45164 B14976.122;45332 B14976.104;35896 B14976.136;44309 B14976.145;42060 B14976.123;45669 B14976.106;39936 B14976.132;44398 B14976.107;45684 B14976.124;45720 B14976.108"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12789 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-549941) 33554432, degreeTerms% "12789 1;12790 -1;22913 -1;31337 -1;38251 -1;44810 -1;23801 -1;32896 -1;44816 -1;44901 -1;29117 -1;38903 -1;40955 -1;45136 -1;33431 -1;39503 -1;45154 -1;45305 -1;29121 -1;38907 -1;40960 -1;45148 -1;33436 -1;39510 -1;45164 -1;45332 -1;35896 -1;44309 -1;42060 -1;45669 -1;39936 -1;44398 -1;45684 -1;45720 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12790 B14976.76;22913 B14976.139;31337 B14976.93;38251 B14976.117;44810 B14976.94;23801 B14976.129;32896 B14976.95;44816 B14976.118;44901 B14976.96;29117 B14976.135;38903 B14976.143;40955 B14976.119;45136 B14976.98;33431 B14976.130;39503 B14976.99;45154 B14976.120;45305 B14976.100;29121 B14976.138;38907 B14976.144;40960 B14976.121;45148 B14976.102;33436 B14976.131;39510 B14976.103;45164 B14976.122;45332 B14976.104;35896 B14976.136;44309 B14976.145;42060 B14976.123;45669 B14976.106;39936 B14976.132;44398 B14976.107;45684 B14976.124;45720 B14976.108"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12796 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-352877) 8388608, degreeTerms% "12796 1;12801 -1;22335 -1;23784 -1;25438 -1;32871 -1;28497 -2;33404 -2;35202 -2;39469 -2;38371 -1;39930 -1;44042 -1;44361 -1;31310 -1;44804 -1;32878 -1;44913 -1;38875 -2;45140 -2;39478 -2;45320 -2;44294 -1;45670 -1;44376 -1;45721 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12801 B14976.76;22335 B14976.77;23784 B14976.78;25438 B14976.79;32871 B14976.80;28497 B14976.81;33404 B14976.82;35202 B14976.83;39469 B14976.84;28497 B14976.85;33404 B14976.86;35202 B14976.87;39469 B14976.88;38371 B14976.89;39930 B14976.90;44042 B14976.91;44361 B14976.92;31310 B14976.93;44804 B14976.142;32878 B14976.95;44913 B14976.96;38875 B14976.143;45140 B14976.98;39478 B14976.99;45320 B14976.100;38875 B14976.144;45140 B14976.140;39478 B14976.103;45320 B14976.104;44294 B14976.145;45670 B14976.106;44376 B14976.107;45721 B14976.108"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12796 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-44383) 524288, degreeTerms% "12796 1;12800 -1;22909 -1;23784 -1;31346 -1;32871 -1;29134 -2;33404 -2;38895 -2;39469 -2;35908 -1;39930 -1;44303 -1;44361 -1;38238 -1;44804 -1;44819 -1;44913 -1;40980 -2;45140 -2;45158 -2;45320 -2;42087 -1;45670 -1;45675 -1;45721 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12800 B14976.76;22909 B14976.109;23784 B14976.78;31346 B14976.110;32871 B14976.80;29134 B14976.111;33404 B14976.82;38895 B14976.112;39469 B14976.84;29134 B14976.113;33404 B14976.86;38895 B14976.114;39469 B14976.88;35908 B14976.115;39930 B14976.90;44303 B14976.116;44361 B14976.92;38238 B14976.146;44804 B14976.142;44819 B14976.118;44913 B14976.96;40980 B14976.165;45140 B14976.98;45158 B14976.120;45320 B14976.100;40980 B14976.147;45140 B14976.140;45158 B14976.122;45320 B14976.104;42087 B14976.166;45670 B14976.106;45675 B14976.124;45721 B14976.108"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15056
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15072

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12796 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1109559) 67108864, degreeTerms% "12796 1;12799 -1;22346 -1;25438 -1;31346 -1;32871 -1;28527 -2;35202 -2;38895 -2;39469 -2;38377 -1;44042 -1;44303 -1;44361 -1;23791 -1;32878 -1;44819 -1;44913 -1;33412 -2;39478 -2;45158 -2;45320 -2;39901 -1;44376 -1;45675 -1;45721 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12799 B14976.76;22346 B14976.125;25438 B14976.79;31346 B14976.110;32871 B14976.80;28527 B14976.126;35202 B14976.83;38895 B14976.112;39469 B14976.84;28527 B14976.127;35202 B14976.87;38895 B14976.114;39469 B14976.88;38377 B14976.128;44042 B14976.91;44303 B14976.116;44361 B14976.92;23791 B14976.129;32878 B14976.95;44819 B14976.118;44913 B14976.96;33412 B14976.130;39478 B14976.99;45158 B14976.120;45320 B14976.100;33412 B14976.131;39478 B14976.103;45158 B14976.122;45320 B14976.104;39901 B14976.132;44376 B14976.107;45675 B14976.124;45721 B14976.108"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12796 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1438757) 33554432, degreeTerms% "12796 1;12798 -1;25691 -1;28497 -1;29134 -1;33404 -1;28527 -1;35202 -1;38895 -1;39469 -1;29697 -1;38371 -1;35908 -1;39930 -1;38377 -1;44042 -1;44303 -1;44361 -1;29082 -1;38875 -1;40980 -1;45140 -1;33412 -1;39478 -1;45158 -1;45320 -1;35887 -1;44294 -1;42087 -1;45670 -1;39901 -1;44376 -1;45675 -1;45721 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12798 B14976.141;25691 B14976.133;28497 B14976.81;29134 B14976.111;33404 B14976.82;28527 B14976.126;35202 B14976.83;38895 B14976.112;39469 B14976.84;29697 B14976.167;38371 B14976.89;35908 B14976.115;39930 B14976.90;38377 B14976.128;44042 B14976.91;44303 B14976.116;44361 B14976.92;29082 B14976.135;38875 B14976.143;40980 B14976.165;45140 B14976.98;33412 B14976.130;39478 B14976.99;45158 B14976.120;45320 B14976.100;35887 B14976.136;44294 B14976.145;42087 B14976.166;45670 B14976.106;39901 B14976.132;44376 B14976.107;45675 B14976.124;45721 B14976.108"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-1438757) 33554432, degreeTerms% "12796 1;12798 -1;25691 -1;28497 -1;29134 -1;33404 -1;28527 -1;35202 -1;38895 -1;39469 -1;29697 -1;38371 -1;35908 -1;39930 -1;38377 -1;44042 -1;44303 -1;44361 -1;29082 -1;38875 -1;40980 -1;45140 -1;33412 -1;39478 -1;45158 -1;45320 -1;35887 -1;44294 -1;42087 -1;45670 -1;39901 -1;44376 -1;45675 -1;45721 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12796 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2299201) 67108864, degreeTerms% "12796 1;12797 -1;22885 -1;31310 -1;38238 -1;44804 -1;23791 -1;32878 -1;44819 -1;44913 -1;29082 -2;38875 -2;40980 -2;45140 -2;33412 -2;39478 -2;45158 -2;45320 -2;35887 -1;44294 -1;42087 -1;45670 -1;39901 -1;44376 -1;45675 -1;45721 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12797 B14976.76;22885 B14976.139;31310 B14976.93;38238 B14976.146;44804 B14976.142;23791 B14976.129;32878 B14976.95;44819 B14976.118;44913 B14976.96;29082 B14976.135;38875 B14976.143;40980 B14976.165;45140 B14976.98;33412 B14976.130;39478 B14976.99;45158 B14976.120;45320 B14976.100;29082 B14976.138;38875 B14976.144;40980 B14976.147;45140 B14976.140;33412 B14976.131;39478 B14976.103;45158 B14976.122;45320 B14976.104;35887 B14976.136;44294 B14976.145;42087 B14976.166;45670 B14976.106;39901 B14976.132;44376 B14976.107;45675 B14976.124;45721 B14976.108"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12802 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1272001) 33554432, degreeTerms% "12802 1;12805 -1;22337 -1;23786 -1;25440 -1;32872 -2;28502 -2;33405 -2;35204 -2;39470 -4;38372 -1;39905 -1;44043 -1;44363 -2;31316 -1;44808 -1;44914 -1;38880 -2;45143 -2;45322 -2;44298 -1;45671 -1;45722 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12805 B14976.152;22337 B14976.77;23786 B14976.78;25440 B14976.79;32872 B14976.80;28502 B14976.81;33405 B14976.82;35204 B14976.83;39470 B14976.84;28502 B14976.85;33405 B14976.86;35204 B14976.87;39470 B14976.88;38372 B14976.89;39905 B14976.90;44043 B14976.91;44363 B14976.92;31316 B14976.93;44808 B14976.142;32872 B14976.95;44914 B14976.96;38880 B14976.143;45143 B14976.98;39470 B14976.99;45322 B14976.100;38880 B14976.144;45143 B14976.140;39470 B14976.103;45322 B14976.104;44298 B14976.145;45671 B14976.106;44363 B14976.107;45722 B14976.108"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12802 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-17383) 67108864, degreeTerms% "12802 1;12803 -1;22889 -1;23786 -1;31316 -1;32872 -1;29090 -2;33405 -2;38880 -2;39470 -2;35893 -1;39905 -1;44298 -1;44363 -1;38240 -1;44808 -2;44914 -1;40982 -2;45143 -4;45322 -2;42088 -1;45671 -2;45722 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12803 B14976.152;22889 B14976.109;23786 B14976.78;31316 B14976.110;32872 B14976.80;29090 B14976.111;33405 B14976.82;38880 B14976.168;39470 B14976.84;29090 B14976.113;33405 B14976.86;38880 B14976.150;39470 B14976.88;35893 B14976.115;39905 B14976.90;44298 B14976.169;44363 B14976.92;38240 B14976.117;44808 B14976.142;44808 B14976.151;44914 B14976.96;40982 B14976.119;45143 B14976.98;45143 B14976.120;45322 B14976.100;40982 B14976.121;45143 B14976.140;45143 B14976.122;45322 B14976.104;42088 B14976.123;45671 B14976.106;45671 B14976.124;45722 B14976.108"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12802 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1272001) 33554432, degreeTerms% "12802 1;12805 -1;22337 -1;25440 -1;31316 -1;32872 -2;28502 -2;35204 -2;38880 -2;39470 -4;38372 -1;44043 -1;44298 -1;44363 -2;23786 -1;44808 -1;44914 -1;33405 -2;45143 -2;45322 -2;39905 -1;45671 -1;45722 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12805 B14976.152;22337 B14976.77;23786 B14976.78;25440 B14976.79;32872 B14976.80;28502 B14976.81;33405 B14976.82;35204 B14976.83;39470 B14976.84;28502 B14976.85;33405 B14976.86;35204 B14976.87;39470 B14976.88;38372 B14976.89;39905 B14976.90;44043 B14976.91;44363 B14976.92;31316 B14976.93;44808 B14976.142;32872 B14976.95;44914 B14976.96;38880 B14976.143;45143 B14976.98;39470 B14976.99;45322 B14976.100;38880 B14976.144;45143 B14976.140;39470 B14976.103;45322 B14976.104;44298 B14976.145;45671 B14976.106;44363 B14976.107;45722 B14976.108"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12802 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-4083709) 67108864, degreeTerms% "12802 1;12804 -1;25692 -1;28502 -2;29090 -2;33405 -2;35204 -1;38880 -2;39470 -2;29698 -1;38372 -2;35893 -2;39905 -2;44043 -1;44298 -2;44363 -2;40982 -1;45143 -2;45322 -1;42088 -1;45671 -2;45722 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12804 B14976.141;25692 B14976.133;28502 B14976.81;29090 B14976.111;33405 B14976.82;28502 B14976.126;35204 B14976.83;38880 B14976.168;39470 B14976.84;29698 B14976.134;38372 B14976.89;35893 B14976.115;39905 B14976.90;38372 B14976.128;44043 B14976.91;44298 B14976.169;44363 B14976.92;29090 B14976.135;38880 B14976.143;40982 B14976.119;45143 B14976.98;33405 B14976.130;39470 B14976.99;45143 B14976.120;45322 B14976.100;35893 B14976.136;44298 B14976.145;42088 B14976.123;45671 B14976.106;39905 B14976.132;44363 B14976.107;45671 B14976.124;45722 B14976.108"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-4083709) 67108864, degreeTerms% "12802 1;12804 -1;25692 -1;28502 -2;29090 -2;33405 -2;35204 -1;38880 -2;39470 -2;29698 -1;38372 -2;35893 -2;39905 -2;44043 -1;44298 -2;44363 -2;40982 -1;45143 -2;45322 -1;42088 -1;45671 -2;45722 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12802 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-17383) 67108864, degreeTerms% "12802 1;12803 -1;22889 -1;31316 -1;38240 -1;44808 -2;23786 -1;32872 -1;44914 -1;29090 -2;38880 -2;40982 -2;45143 -4;33405 -2;39470 -2;45322 -2;35893 -1;44298 -1;42088 -1;45671 -2;39905 -1;44363 -1;45722 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12803 B14976.152;22889 B14976.109;23786 B14976.78;31316 B14976.110;32872 B14976.80;29090 B14976.111;33405 B14976.82;38880 B14976.168;39470 B14976.84;29090 B14976.113;33405 B14976.86;38880 B14976.150;39470 B14976.88;35893 B14976.115;39905 B14976.90;44298 B14976.169;44363 B14976.92;38240 B14976.117;44808 B14976.142;44808 B14976.151;44914 B14976.96;40982 B14976.119;45143 B14976.98;45143 B14976.120;45322 B14976.100;40982 B14976.121;45143 B14976.140;45143 B14976.122;45322 B14976.104;42088 B14976.123;45671 B14976.106;45671 B14976.124;45722 B14976.108"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12806 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-4785) 33554432, degreeTerms% "12806 1;12811 -1;22338 -1;23787 -1;25442 -1;32874 -1;28503 -2;33407 -2;35207 -2;39472 -2;38373 -1;39912 -1;44044 -1;44364 -1;31311 -1;44807 -1;32880 -1;44918 -1;38877 -2;45149 -2;39480 -2;45328 -2;44296 -1;45672 -1;44377 -1;45723 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12811 B14976.76;22338 B14976.77;23787 B14976.78;25442 B14976.79;32874 B14976.80;28503 B14976.81;33407 B14976.82;35207 B14976.83;39472 B14976.84;28503 B14976.85;33407 B14976.86;35207 B14976.87;39472 B14976.88;38373 B14976.89;39912 B14976.90;44044 B14976.91;44364 B14976.92;31311 B14976.93;44807 B14976.142;32880 B14976.95;44918 B14976.96;38877 B14976.143;45149 B14976.98;39480 B14976.99;45328 B14976.100;38877 B14976.144;45149 B14976.140;39480 B14976.103;45328 B14976.104;44296 B14976.145;45672 B14976.106;44377 B14976.107;45723 B14976.108"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12806 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-816839) 16777216, degreeTerms% "12806 1;12810 -1;22895 -1;23787 -1;31323 -1;32874 -1;29099 -2;33407 -2;38896 -2;39472 -2;35886 -1;39912 -1;44304 -1;44364 -1;38234 -1;44807 -1;44814 -1;44918 -1;40977 -2;45149 -2;45159 -2;45328 -2;42082 -1;45672 -1;45676 -1;45723 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12810 B14976.76;22895 B14976.109;23787 B14976.78;31323 B14976.110;32874 B14976.80;29099 B14976.111;33407 B14976.82;38896 B14976.112;39472 B14976.84;29099 B14976.113;33407 B14976.86;38896 B14976.114;39472 B14976.88;35886 B14976.115;39912 B14976.90;44304 B14976.116;44364 B14976.92;38234 B14976.146;44807 B14976.142;44814 B14976.151;44918 B14976.96;40977 B14976.165;45149 B14976.98;45159 B14976.160;45328 B14976.100;40977 B14976.147;45149 B14976.140;45159 B14976.153;45328 B14976.104;42082 B14976.166;45672 B14976.106;45676 B14976.124;45723 B14976.108"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12806 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-694533) 16777216, degreeTerms% "12806 1;12809 -1;22347 -1;25442 -1;31323 -1;32874 -1;28528 -2;35207 -2;38896 -2;39472 -2;38378 -1;44044 -1;44304 -1;44364 -1;23792 -1;32880 -1;44814 -1;44918 -1;33414 -2;39480 -2;45159 -2;45328 -2;39902 -1;44377 -1;45676 -1;45723 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12809 B14976.76;22347 B14976.125;25442 B14976.79;31323 B14976.110;32874 B14976.80;28528 B14976.126;35207 B14976.83;38896 B14976.112;39472 B14976.84;28528 B14976.127;35207 B14976.87;38896 B14976.114;39472 B14976.88;38378 B14976.128;44044 B14976.91;44304 B14976.116;44364 B14976.92;23792 B14976.129;32880 B14976.95;44814 B14976.151;44918 B14976.96;33414 B14976.130;39480 B14976.99;45159 B14976.160;45328 B14976.100;33414 B14976.131;39480 B14976.103;45159 B14976.153;45328 B14976.104;39902 B14976.132;44377 B14976.107;45676 B14976.124;45723 B14976.108"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12806 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-5562333) 67108864, degreeTerms% "12806 1;12808 -1;25693 -1;28503 -1;29099 -1;33407 -1;28528 -1;35207 -1;38896 -1;39472 -1;29696 -1;38373 -1;35886 -1;39912 -1;38378 -1;44044 -1;44304 -1;44364 -1;29083 -1;38877 -1;40977 -1;45149 -1;33414 -1;39480 -1;45159 -1;45328 -1;35882 -1;44296 -1;42082 -1;45672 -1;39902 -1;44377 -1;45676 -1;45723 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12808 B14976.141;25693 B14976.133;28503 B14976.81;29099 B14976.111;33407 B14976.82;28528 B14976.126;35207 B14976.83;38896 B14976.112;39472 B14976.84;29696 B14976.167;38373 B14976.89;35886 B14976.115;39912 B14976.90;38378 B14976.128;44044 B14976.91;44304 B14976.116;44364 B14976.92;29083 B14976.135;38877 B14976.143;40977 B14976.165;45149 B14976.98;33414 B14976.130;39480 B14976.99;45159 B14976.160;45328 B14976.100;35882 B14976.136;44296 B14976.145;42082 B14976.166;45672 B14976.106;39902 B14976.132;44377 B14976.107;45676 B14976.124;45723 B14976.108"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-5562333) 67108864, degreeTerms% "12806 1;12808 -1;25693 -1;28503 -1;29099 -1;33407 -1;28528 -1;35207 -1;38896 -1;39472 -1;29696 -1;38373 -1;35886 -1;39912 -1;38378 -1;44044 -1;44304 -1;44364 -1;29083 -1;38877 -1;40977 -1;45149 -1;33414 -1;39480 -1;45159 -1;45328 -1;35882 -1;44296 -1;42082 -1;45672 -1;39902 -1;44377 -1;45676 -1;45723 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12806 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1759609) 67108864, degreeTerms% "12806 1;12807 -1;22886 -1;31311 -1;38234 -1;44807 -1;23792 -1;32880 -1;44814 -1;44918 -1;29083 -2;38877 -2;40977 -2;45149 -2;33414 -2;39480 -2;45159 -2;45328 -2;35882 -1;44296 -1;42082 -1;45672 -1;39902 -1;44377 -1;45676 -1;45723 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12807 B14976.76;22886 B14976.139;31311 B14976.93;38234 B14976.146;44807 B14976.142;23792 B14976.129;32880 B14976.95;44814 B14976.151;44918 B14976.96;29083 B14976.135;38877 B14976.143;40977 B14976.165;45149 B14976.98;33414 B14976.130;39480 B14976.99;45159 B14976.160;45328 B14976.100;29083 B14976.138;38877 B14976.144;40977 B14976.147;45149 B14976.140;33414 B14976.131;39480 B14976.103;45159 B14976.153;45328 B14976.104;35882 B14976.136;44296 B14976.145;42082 B14976.166;45672 B14976.106;39902 B14976.132;44377 B14976.107;45676 B14976.124;45723 B14976.108"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15072
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15088

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12812 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-135455) 8388608, degreeTerms% "12812 1;12817 -1;22340 -1;23790 -1;25443 -1;32877 -1;28500 -2;33409 -2;35206 -2;39477 -2;38374 -1;39931 -1;44045 -1;44368 -1;31317 -1;44812 -1;32883 -1;44915 -1;38882 -2;45146 -2;39485 -2;45325 -2;44299 -1;45674 -1;44381 -1;45724 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12817 B14976.76;22340 B14976.77;23790 B14976.78;25443 B14976.79;32877 B14976.80;28500 B14976.81;33409 B14976.82;35206 B14976.83;39477 B14976.84;28500 B14976.85;33409 B14976.86;35206 B14976.87;39477 B14976.88;38374 B14976.89;39931 B14976.90;44045 B14976.91;44368 B14976.92;31317 B14976.93;44812 B14976.142;32883 B14976.95;44915 B14976.96;38882 B14976.143;45146 B14976.98;39485 B14976.99;45325 B14976.100;38882 B14976.144;45146 B14976.140;39485 B14976.103;45325 B14976.104;44299 B14976.145;45674 B14976.106;44381 B14976.107;45724 B14976.108"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12812 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-120627) 33554432, degreeTerms% "12812 1;12816 -1;22910 -1;23790 -1;31347 -1;32877 -1;29120 -2;33409 -2;38901 -2;39477 -2;35897 -1;39931 -1;44307 -1;44368 -1;38242 -1;44812 -1;44820 -1;44915 -1;40958 -2;45146 -2;45161 -2;45325 -2;42063 -1;45674 -1;45678 -1;45724 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12816 B14976.76;22910 B14976.109;23790 B14976.78;31347 B14976.110;32877 B14976.80;29120 B14976.111;33409 B14976.82;38901 B14976.112;39477 B14976.84;29120 B14976.113;33409 B14976.86;38901 B14976.114;39477 B14976.88;35897 B14976.115;39931 B14976.90;44307 B14976.116;44368 B14976.92;38242 B14976.146;44812 B14976.142;44820 B14976.118;44915 B14976.96;40958 B14976.165;45146 B14976.98;45161 B14976.120;45325 B14976.100;40958 B14976.147;45146 B14976.140;45161 B14976.122;45325 B14976.104;42063 B14976.166;45674 B14976.106;45678 B14976.124;45724 B14976.108"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12812 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1718767) 67108864, degreeTerms% "12812 1;12815 -1;22349 -1;25443 -1;31347 -1;32877 -1;28520 -2;35206 -2;38901 -2;39477 -2;38379 -1;44045 -1;44307 -1;44368 -1;23794 -1;32883 -1;44820 -1;44915 -1;33416 -2;39485 -2;45161 -2;45325 -2;39906 -1;44381 -1;45678 -1;45724 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12815 B14976.76;22349 B14976.125;25443 B14976.79;31347 B14976.110;32877 B14976.80;28520 B14976.126;35206 B14976.83;38901 B14976.112;39477 B14976.84;28520 B14976.127;35206 B14976.87;38901 B14976.114;39477 B14976.88;38379 B14976.128;44045 B14976.91;44307 B14976.116;44368 B14976.92;23794 B14976.129;32883 B14976.95;44820 B14976.118;44915 B14976.96;33416 B14976.130;39485 B14976.99;45161 B14976.120;45325 B14976.100;33416 B14976.131;39485 B14976.103;45161 B14976.122;45325 B14976.104;39906 B14976.132;44381 B14976.107;45678 B14976.124;45724 B14976.108"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12812 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1671905) 67108864, degreeTerms% "12812 1;12814 -1;25680 -1;28500 -1;29120 -1;33409 -1;28520 -1;35206 -1;38901 -1;39477 -1;29681 -1;38374 -1;35897 -1;39931 -1;38379 -1;44045 -1;44307 -1;44368 -1;29086 -1;38882 -1;40958 -1;45146 -1;33416 -1;39485 -1;45161 -1;45325 -1;35889 -1;44299 -1;42063 -1;45674 -1;39906 -1;44381 -1;45678 -1;45724 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12814 B14976.141;25680 B14976.133;28500 B14976.81;29120 B14976.111;33409 B14976.82;28520 B14976.126;35206 B14976.83;38901 B14976.112;39477 B14976.84;29681 B14976.167;38374 B14976.89;35897 B14976.115;39931 B14976.90;38379 B14976.128;44045 B14976.91;44307 B14976.116;44368 B14976.92;29086 B14976.135;38882 B14976.143;40958 B14976.165;45146 B14976.98;33416 B14976.130;39485 B14976.99;45161 B14976.120;45325 B14976.100;35889 B14976.136;44299 B14976.145;42063 B14976.166;45674 B14976.106;39906 B14976.132;44381 B14976.107;45678 B14976.124;45724 B14976.108"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1671905) 67108864, degreeTerms% "12812 1;12814 -1;25680 -1;28500 -1;29120 -1;33409 -1;28520 -1;35206 -1;38901 -1;39477 -1;29681 -1;38374 -1;35897 -1;39931 -1;38379 -1;44045 -1;44307 -1;44368 -1;29086 -1;38882 -1;40958 -1;45146 -1;33416 -1;39485 -1;45161 -1;45325 -1;35889 -1;44299 -1;42063 -1;45674 -1;39906 -1;44381 -1;45678 -1;45724 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12812 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-116241) 8388608, degreeTerms% "12812 1;12813 -1;22890 -1;31317 -1;38242 -1;44812 -1;23794 -1;32883 -1;44820 -1;44915 -1;29086 -2;38882 -2;40958 -2;45146 -2;33416 -2;39485 -2;45161 -2;45325 -2;35889 -1;44299 -1;42063 -1;45674 -1;39906 -1;44381 -1;45678 -1;45724 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12813 B14976.76;22890 B14976.139;31317 B14976.93;38242 B14976.146;44812 B14976.142;23794 B14976.129;32883 B14976.95;44820 B14976.118;44915 B14976.96;29086 B14976.135;38882 B14976.143;40958 B14976.165;45146 B14976.98;33416 B14976.130;39485 B14976.99;45161 B14976.120;45325 B14976.100;29086 B14976.138;38882 B14976.144;40958 B14976.147;45146 B14976.140;33416 B14976.131;39485 B14976.103;45161 B14976.122;45325 B14976.104;35889 B14976.136;44299 B14976.145;42063 B14976.166;45674 B14976.106;39906 B14976.132;44381 B14976.107;45678 B14976.124;45724 B14976.108"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12818 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-258413) 16777216, degreeTerms% "12818 1;12821 -1;22350 -1;23795 -1;25448 -1;32889 -2;28530 -2;33425 -2;35218 -2;39493 -4;38382 -1;39909 -1;44046 -1;44382 -2;31318 -1;44813 -1;44925 -1;38895 -2;45162 -2;45346 -2;44303 -1;45679 -1;45725 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12821 B14976.152;22350 B14976.77;23795 B14976.78;25448 B14976.79;32889 B14976.80;28530 B14976.81;33425 B14976.82;35218 B14976.83;39493 B14976.84;28530 B14976.85;33425 B14976.86;35218 B14976.87;39493 B14976.88;38382 B14976.89;39909 B14976.90;44046 B14976.91;44382 B14976.92;31318 B14976.93;44813 B14976.142;32889 B14976.95;44925 B14976.96;38895 B14976.143;45162 B14976.170;39493 B14976.99;45346 B14976.100;38895 B14976.144;45162 B14976.102;39493 B14976.103;45346 B14976.104;44303 B14976.145;45679 B14976.106;44382 B14976.107;45725 B14976.108"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12818 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2370421) 33554432, degreeTerms% "12818 1;12819 -1;22892 -1;23795 -1;31318 -1;32889 -1;29092 -2;33425 -2;38895 -2;39493 -2;35881 -1;39909 -1;44303 -1;44382 -1;38233 -1;44813 -2;44925 -1;40976 -2;45162 -4;45346 -2;42080 -1;45679 -2;45725 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12819 B14976.152;22892 B14976.109;23795 B14976.78;31318 B14976.110;32889 B14976.80;29092 B14976.111;33425 B14976.82;38895 B14976.168;39493 B14976.84;29092 B14976.113;33425 B14976.86;38895 B14976.150;39493 B14976.88;35881 B14976.115;39909 B14976.90;44303 B14976.169;44382 B14976.92;38233 B14976.117;44813 B14976.142;44813 B14976.151;44925 B14976.96;40976 B14976.119;45162 B14976.170;45162 B14976.160;45346 B14976.100;40976 B14976.121;45162 B14976.102;45162 B14976.153;45346 B14976.104;42080 B14976.123;45679 B14976.106;45679 B14976.124;45725 B14976.108"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12818 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-258413) 16777216, degreeTerms% "12818 1;12821 -1;22350 -1;25448 -1;31318 -1;32889 -2;28530 -2;35218 -2;38895 -2;39493 -4;38382 -1;44046 -1;44303 -1;44382 -2;23795 -1;44813 -1;44925 -1;33425 -2;45162 -2;45346 -2;39909 -1;45679 -1;45725 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12821 B14976.152;22350 B14976.77;23795 B14976.78;25448 B14976.79;32889 B14976.80;28530 B14976.81;33425 B14976.82;35218 B14976.83;39493 B14976.84;28530 B14976.85;33425 B14976.86;35218 B14976.87;39493 B14976.88;38382 B14976.89;39909 B14976.90;44046 B14976.91;44382 B14976.92;31318 B14976.93;44813 B14976.142;32889 B14976.95;44925 B14976.96;38895 B14976.143;45162 B14976.170;39493 B14976.99;45346 B14976.100;38895 B14976.144;45162 B14976.102;39493 B14976.103;45346 B14976.104;44303 B14976.145;45679 B14976.106;44382 B14976.107;45725 B14976.108"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12818 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-15917) 4194304, degreeTerms% "12818 1;12820 -1;25694 -1;28530 -2;29092 -2;33425 -2;35218 -1;38895 -2;39493 -2;29695 -1;38382 -2;35881 -2;39909 -2;44046 -1;44303 -2;44382 -2;40976 -1;45162 -2;45346 -1;42080 -1;45679 -2;45725 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12820 B14976.141;25694 B14976.133;28530 B14976.81;29092 B14976.111;33425 B14976.82;28530 B14976.126;35218 B14976.83;38895 B14976.168;39493 B14976.84;29695 B14976.134;38382 B14976.89;35881 B14976.115;39909 B14976.90;38382 B14976.128;44046 B14976.91;44303 B14976.169;44382 B14976.92;29092 B14976.135;38895 B14976.143;40976 B14976.119;45162 B14976.170;33425 B14976.130;39493 B14976.99;45162 B14976.160;45346 B14976.100;35881 B14976.136;44303 B14976.145;42080 B14976.123;45679 B14976.106;39909 B14976.132;44382 B14976.107;45679 B14976.124;45725 B14976.108"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-15917) 4194304, degreeTerms% "12818 1;12820 -1;25694 -1;28530 -2;29092 -2;33425 -2;35218 -1;38895 -2;39493 -2;29695 -1;38382 -2;35881 -2;39909 -2;44046 -1;44303 -2;44382 -2;40976 -1;45162 -2;45346 -1;42080 -1;45679 -2;45725 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12818 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2370421) 33554432, degreeTerms% "12818 1;12819 -1;22892 -1;31318 -1;38233 -1;44813 -2;23795 -1;32889 -1;44925 -1;29092 -2;38895 -2;40976 -2;45162 -4;33425 -2;39493 -2;45346 -2;35881 -1;44303 -1;42080 -1;45679 -2;39909 -1;44382 -1;45725 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12819 B14976.152;22892 B14976.109;23795 B14976.78;31318 B14976.110;32889 B14976.80;29092 B14976.111;33425 B14976.82;38895 B14976.168;39493 B14976.84;29092 B14976.113;33425 B14976.86;38895 B14976.150;39493 B14976.88;35881 B14976.115;39909 B14976.90;44303 B14976.169;44382 B14976.92;38233 B14976.117;44813 B14976.142;44813 B14976.151;44925 B14976.96;40976 B14976.119;45162 B14976.170;45162 B14976.160;45346 B14976.100;40976 B14976.121;45162 B14976.102;45162 B14976.153;45346 B14976.104;42080 B14976.123;45679 B14976.106;45679 B14976.124;45725 B14976.108"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12822 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-579903) 67108864, degreeTerms% "12822 1;12825 -1;22352 -1;23798 -1;25449 -1;32892 -2;28521 -2;33427 -2;35217 -2;39498 -4;38383 -1;39913 -1;44047 -1;44386 -2;31324 -1;44818 -1;44921 -1;38898 -2;45165 -2;45342 -2;44305 -1;45681 -1;45726 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12825 B14976.152;22352 B14976.77;23798 B14976.78;25449 B14976.79;32892 B14976.80;28521 B14976.81;33427 B14976.82;35217 B14976.83;39498 B14976.84;28521 B14976.85;33427 B14976.86;35217 B14976.87;39498 B14976.88;38383 B14976.89;39913 B14976.90;44047 B14976.91;44386 B14976.92;31324 B14976.93;44818 B14976.142;32892 B14976.95;44921 B14976.96;38898 B14976.143;45165 B14976.170;39498 B14976.99;45342 B14976.100;38898 B14976.144;45165 B14976.102;39498 B14976.103;45342 B14976.104;44305 B14976.145;45681 B14976.106;44386 B14976.107;45726 B14976.108"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12822 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-464967) 67108864, degreeTerms% "12822 1;12823 -1;22896 -1;23798 -1;31324 -1;32892 -1;29095 -2;33427 -2;38898 -2;39498 -2;35883 -1;39913 -1;44305 -1;44386 -1;38236 -1;44818 -2;44921 -1;40957 -2;45165 -4;45342 -2;42061 -1;45681 -2;45726 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12823 B14976.152;22896 B14976.109;23798 B14976.78;31324 B14976.110;32892 B14976.80;29095 B14976.111;33427 B14976.82;38898 B14976.168;39498 B14976.84;29095 B14976.113;33427 B14976.86;38898 B14976.150;39498 B14976.88;35883 B14976.115;39913 B14976.90;44305 B14976.169;44386 B14976.92;38236 B14976.117;44818 B14976.142;44818 B14976.151;44921 B14976.96;40957 B14976.119;45165 B14976.170;45165 B14976.160;45342 B14976.100;40957 B14976.121;45165 B14976.102;45165 B14976.153;45342 B14976.104;42061 B14976.123;45681 B14976.106;45681 B14976.124;45726 B14976.108"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12822 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-579903) 67108864, degreeTerms% "12822 1;12825 -1;22352 -1;25449 -1;31324 -1;32892 -2;28521 -2;35217 -2;38898 -2;39498 -4;38383 -1;44047 -1;44305 -1;44386 -2;23798 -1;44818 -1;44921 -1;33427 -2;45165 -2;45342 -2;39913 -1;45681 -1;45726 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12825 B14976.152;22352 B14976.77;23798 B14976.78;25449 B14976.79;32892 B14976.80;28521 B14976.81;33427 B14976.82;35217 B14976.83;39498 B14976.84;28521 B14976.85;33427 B14976.86;35217 B14976.87;39498 B14976.88;38383 B14976.89;39913 B14976.90;44047 B14976.91;44386 B14976.92;31324 B14976.93;44818 B14976.142;32892 B14976.95;44921 B14976.96;38898 B14976.143;45165 B14976.170;39498 B14976.99;45342 B14976.100;38898 B14976.144;45165 B14976.102;39498 B14976.103;45342 B14976.104;44305 B14976.145;45681 B14976.106;44386 B14976.107;45726 B14976.108"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12822 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-945911) 33554432, degreeTerms% "12822 1;12824 -1;25681 -1;28521 -2;29095 -2;33427 -2;35217 -1;38898 -2;39498 -2;29680 -1;38383 -2;35883 -2;39913 -2;44047 -1;44305 -2;44386 -2;40957 -1;45165 -2;45342 -1;42061 -1;45681 -2;45726 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12824 B14976.141;25681 B14976.133;28521 B14976.81;29095 B14976.111;33427 B14976.82;28521 B14976.126;35217 B14976.83;38898 B14976.168;39498 B14976.84;29680 B14976.134;38383 B14976.89;35883 B14976.115;39913 B14976.90;38383 B14976.128;44047 B14976.91;44305 B14976.169;44386 B14976.92;29095 B14976.135;38898 B14976.143;40957 B14976.119;45165 B14976.170;33427 B14976.130;39498 B14976.99;45165 B14976.160;45342 B14976.100;35883 B14976.136;44305 B14976.145;42061 B14976.123;45681 B14976.106;39913 B14976.132;44386 B14976.107;45681 B14976.124;45726 B14976.108"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex3 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows15088
end
