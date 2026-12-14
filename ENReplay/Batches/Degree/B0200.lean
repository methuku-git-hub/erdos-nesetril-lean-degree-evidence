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
public import EN.Certificate.ReplayDegreeMaskMoves.Rows12672
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919
public import ENReplay.Keys.P020
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P036
public import ENReplay.Keys.P037
public import ENReplay.Keys.P044
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P049
public import ENReplay.Keys.P050
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P056
public import ENReplay.Keys.P061
public import ENReplay.Keys.P062
public import ENReplay.Keys.P064
public import ENReplay.Keys.P065
public import ENReplay.Keys.P066
public import ENReplay.Keys.P067
public import ENReplay.Keys.P068
public import ENReplay.Keys.P069

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows12800

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10766 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-221283) 16777216, degreeTerms% "10766 1;10769 -1;26469 -1;27378 -1;29040 -1;29576 -1;29054 -1;29591 -1;31853 -1;31996 -1;37132 -1;37444 -1;37646 -1;37757 -1;39351 -1;39703 -1;40102 -1;40271 -1;37165 -1;37457 -1;39366 -1;39719 -1;37661 -1;37770 -1;40118 -1;40286 -1;42232 -1;42292 -1;42570 -1;42690 -1;42585 -1;42705 -1;42796 -1;42843 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10769 B12672.80;26469 B12672.137;27378 B12672.145;29040 B12672.150;29576 B12672.86;29054 B12672.130;29591 B12672.87;31853 B12672.116;31996 B12672.88;37132 B12672.138;37444 B12672.146;37646 B12672.152;37757 B12672.94;39351 B12672.132;39703 B12672.95;40102 B12672.120;40271 B12672.96;37165 B12672.139;37457 B12672.101;39366 B12672.123;39719 B12672.102;37661 B12672.134;37770 B12672.103;40118 B12672.124;40286 B12672.104;42232 B12672.140;42292 B12672.109;42570 B12672.127;42690 B12672.110;42585 B12672.136;42705 B12672.111;42796 B12672.128;42843 B12672.112"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10766 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-114981) 8388608, degreeTerms% "10766 1;10768 -1;28196 -1;28848 -1;29415 -1;30153 -1;32780 -1;33022 -1;33978 -1;34294 -1;37132 -1;37444 -1;37646 -1;37757 -1;39351 -1;39703 -1;40102 -1;40271 -1;40918 -1;41078 -1;41272 -1;41409 -1;41286 -1;41422 -1;41983 -1;42037 -1;42232 -1;42292 -1;42570 -1;42690 -1;42585 -1;42705 -1;42796 -1;42843 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10768 B12672.80;28196 B12672.141;28848 B12672.89;29415 B12672.117;30153 B12672.90;32780 B12672.131;33022 B12672.91;33978 B12672.151;34294 B12672.92;37132 B12672.138;37444 B12672.146;37646 B12672.152;37757 B12672.94;39351 B12672.132;39703 B12672.95;40102 B12672.120;40271 B12672.96;40918 B12672.142;41078 B12672.105;41272 B12672.125;41409 B12672.147;41286 B12672.135;41422 B12672.107;41983 B12672.126;42037 B12672.148;42232 B12672.140;42292 B12672.109;42570 B12672.127;42690 B12672.110;42585 B12672.136;42705 B12672.111;42796 B12672.128;42843 B12672.112"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10766 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-712355) 33554432, degreeTerms% "10766 1;10767 -1;28219 -1;28873 -1;32795 -1;33035 -1;29475 -1;30168 -1;33993 -1;34311 -1;37165 -1;37457 -1;39366 -1;39719 -1;37661 -1;37770 -1;40118 -1;40286 -1;40918 -1;41078 -1;41272 -1;41409 -1;41286 -1;41422 -1;41983 -1;42037 -1;42232 -1;42292 -1;42570 -1;42690 -1;42585 -1;42705 -1;42796 -1;42843 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10767 B12672.80;28219 B12672.143;28873 B12672.97;32795 B12672.121;33035 B12672.98;29475 B12672.133;30168 B12672.99;33993 B12672.122;34311 B12672.100;37165 B12672.139;37457 B12672.101;39366 B12672.123;39719 B12672.102;37661 B12672.134;37770 B12672.103;40118 B12672.124;40286 B12672.104;40918 B12672.142;41078 B12672.105;41272 B12672.125;41409 B12672.147;41286 B12672.135;41422 B12672.107;41983 B12672.126;42037 B12672.148;42232 B12672.140;42292 B12672.109;42570 B12672.127;42690 B12672.110;42585 B12672.136;42705 B12672.111;42796 B12672.128;42843 B12672.112"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10773 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-526303) 67108864, degreeTerms% "10773 1;10779 -1;18799 -1;20605 -1;20616 -1;21358 -1;27379 -1;29578 -1;29592 -1;31997 -1;28849 -1;30154 -1;33023 -1;34295 -1;37445 -1;37758 -1;39704 -1;40272 -1;28871 -1;33034 -1;30167 -1;34310 -1;37458 -1;39720 -1;37771 -1;40287 -1;41077 -1;41409 -1;41421 -1;42037 -1;42293 -1;42691 -1;42706 -1;42844 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10779 B12672.80;18799 B12672.81;20605 B12672.82;20616 B12672.83;21358 B12672.84;27379 B12672.85;29578 B12672.86;29592 B12672.87;31997 B12672.88;28849 B12672.89;30154 B12672.90;33023 B12672.91;34295 B12672.92;37445 B12672.93;37758 B12672.94;39704 B12672.95;40272 B12672.96;28871 B12672.97;33034 B12672.98;30167 B12672.99;34310 B12672.100;37458 B12672.101;39720 B12672.102;37771 B12672.103;40287 B12672.104;41077 B12672.105;41409 B12672.106;41421 B12672.107;42037 B12672.108;42293 B12672.109;42691 B12672.110;42706 B12672.111;42844 B12672.112"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10773 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-17817) 2097152, degreeTerms% "10773 1;10778 -1;19663 -1;20605 -1;21262 -1;21358 -1;29043 -1;29578 -1;31855 -1;31997 -1;29417 -1;30154 -1;33979 -1;34295 -1;37649 -1;37758 -1;40103 -1;40272 -1;32793 -1;33034 -1;33992 -1;34310 -1;39367 -1;39720 -1;40119 -1;40287 -1;41271 -1;41409 -1;41982 -1;42037 -1;42571 -1;42691 -1;42797 -1;42844 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10778 B12672.80;19663 B12672.113;20605 B12672.82;21262 B12672.149;21358 B12672.84;29043 B12672.150;29578 B12672.86;31855 B12672.116;31997 B12672.88;29417 B12672.117;30154 B12672.90;33979 B12672.151;34295 B12672.92;37649 B12672.152;37758 B12672.94;40103 B12672.120;40272 B12672.96;32793 B12672.121;33034 B12672.98;33992 B12672.122;34310 B12672.100;39367 B12672.123;39720 B12672.102;40119 B12672.124;40287 B12672.104;41271 B12672.125;41409 B12672.106;41982 B12672.126;42037 B12672.108;42571 B12672.127;42691 B12672.110;42797 B12672.128;42844 B12672.112"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10773 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1111203) 67108864, degreeTerms% "10773 1;10777 -1;19710 -1;20616 -1;21262 -1;21358 -1;29055 -1;29592 -1;31855 -1;31997 -1;32781 -1;33023 -1;33979 -1;34295 -1;39352 -1;39704 -1;40103 -1;40272 -1;29473 -1;30167 -1;33992 -1;34310 -1;37662 -1;37771 -1;40119 -1;40287 -1;41285 -1;41421 -1;41982 -1;42037 -1;42586 -1;42706 -1;42797 -1;42844 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10777 B12672.80;19710 B12672.129;20616 B12672.83;21262 B12672.149;21358 B12672.84;29055 B12672.130;29592 B12672.87;31855 B12672.116;31997 B12672.88;32781 B12672.131;33023 B12672.91;33979 B12672.151;34295 B12672.92;39352 B12672.132;39704 B12672.95;40103 B12672.120;40272 B12672.96;29473 B12672.133;30167 B12672.99;33992 B12672.122;34310 B12672.100;37662 B12672.134;37771 B12672.103;40119 B12672.124;40287 B12672.104;41285 B12672.135;41421 B12672.107;41982 B12672.126;42037 B12672.108;42586 B12672.136;42706 B12672.111;42797 B12672.128;42844 B12672.112"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10773 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-658769) 67108864, degreeTerms% "10773 1;10776 -1;26486 -1;27379 -1;29043 -1;29578 -1;29055 -1;29592 -1;31855 -1;31997 -1;37134 -1;37445 -1;37649 -1;37758 -1;39352 -1;39704 -1;40103 -1;40272 -1;37167 -1;37458 -1;39367 -1;39720 -1;37662 -1;37771 -1;40119 -1;40287 -1;42233 -1;42293 -1;42571 -1;42691 -1;42586 -1;42706 -1;42797 -1;42844 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10776 B12672.80;26486 B12672.137;27379 B12672.85;29043 B12672.150;29578 B12672.86;29055 B12672.130;29592 B12672.87;31855 B12672.116;31997 B12672.88;37134 B12672.138;37445 B12672.93;37649 B12672.152;37758 B12672.94;39352 B12672.132;39704 B12672.95;40103 B12672.120;40272 B12672.96;37167 B12672.139;37458 B12672.101;39367 B12672.123;39720 B12672.102;37662 B12672.134;37771 B12672.103;40119 B12672.124;40287 B12672.104;42233 B12672.140;42293 B12672.109;42571 B12672.127;42691 B12672.110;42586 B12672.136;42706 B12672.111;42797 B12672.128;42844 B12672.112"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10773 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-497669) 33554432, degreeTerms% "10773 1;10775 -1;28197 -1;28849 -1;29417 -1;30154 -1;32781 -1;33023 -1;33979 -1;34295 -1;37134 -1;37445 -1;37649 -1;37758 -1;39352 -1;39704 -1;40103 -1;40272 -1;40917 -1;41077 -1;41271 -1;41409 -1;41285 -1;41421 -1;41982 -1;42037 -1;42233 -1;42293 -1;42571 -1;42691 -1;42586 -1;42706 -1;42797 -1;42844 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10775 B12672.80;28197 B12672.141;28849 B12672.89;29417 B12672.117;30154 B12672.90;32781 B12672.131;33023 B12672.91;33979 B12672.151;34295 B12672.92;37134 B12672.138;37445 B12672.93;37649 B12672.152;37758 B12672.94;39352 B12672.132;39704 B12672.95;40103 B12672.120;40272 B12672.96;40917 B12672.142;41077 B12672.105;41271 B12672.125;41409 B12672.106;41285 B12672.135;41421 B12672.107;41982 B12672.126;42037 B12672.108;42233 B12672.140;42293 B12672.109;42571 B12672.127;42691 B12672.110;42586 B12672.136;42706 B12672.111;42797 B12672.128;42844 B12672.112"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10773 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-872855) 67108864, degreeTerms% "10773 1;10774 -1;28217 -1;28871 -1;32793 -1;33034 -1;29473 -1;30167 -1;33992 -1;34310 -1;37167 -1;37458 -1;39367 -1;39720 -1;37662 -1;37771 -1;40119 -1;40287 -1;40917 -1;41077 -1;41271 -1;41409 -1;41285 -1;41421 -1;41982 -1;42037 -1;42233 -1;42293 -1;42571 -1;42691 -1;42586 -1;42706 -1;42797 -1;42844 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10774 B12672.80;28217 B12672.143;28871 B12672.97;32793 B12672.121;33034 B12672.98;29473 B12672.133;30167 B12672.99;33992 B12672.122;34310 B12672.100;37167 B12672.139;37458 B12672.101;39367 B12672.123;39720 B12672.102;37662 B12672.134;37771 B12672.103;40119 B12672.124;40287 B12672.104;40917 B12672.142;41077 B12672.105;41271 B12672.125;41409 B12672.106;41285 B12672.135;41421 B12672.107;41982 B12672.126;42037 B12672.108;42233 B12672.140;42293 B12672.109;42571 B12672.127;42691 B12672.110;42586 B12672.136;42706 B12672.111;42797 B12672.128;42844 B12672.112"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10780 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1368125) 67108864, degreeTerms% "10780 1;10786 -1;18800 -1;20606 -1;20613 -1;21359 -1;27380 -1;29579 -1;29588 -1;31998 -1;28852 -1;30156 -1;33025 -1;34298 -1;37446 -1;37759 -1;39706 -1;40274 -1;28869 -1;33032 -1;30165 -1;34307 -1;37455 -1;39716 -1;37768 -1;40283 -1;41080 -1;41411 -1;41420 -1;42040 -1;42294 -1;42692 -1;42703 -1;42845 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10786 B12672.80;18800 B12672.81;20606 B12672.82;20613 B12672.83;21359 B12672.84;27380 B12672.85;29579 B12672.86;29588 B12672.87;31998 B12672.88;28852 B12672.89;30156 B12672.90;33025 B12672.91;34298 B12672.92;37446 B12672.93;37759 B12672.94;39706 B12672.95;40274 B12672.96;28869 B12672.97;33032 B12672.98;30165 B12672.99;34307 B12672.100;37455 B12672.101;39716 B12672.102;37768 B12672.103;40283 B12672.104;41080 B12672.105;41411 B12672.106;41420 B12672.107;42040 B12672.108;42294 B12672.109;42692 B12672.110;42703 B12672.111;42845 B12672.112"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10780 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-427519) 33554432, degreeTerms% "10780 1;10785 -1;19669 -1;20606 -1;21263 -1;21359 -1;29044 -1;29579 -1;31856 -1;31998 -1;29424 -1;30156 -1;33981 -1;34298 -1;37650 -1;37759 -1;40105 -1;40274 -1;32791 -1;33032 -1;33989 -1;34307 -1;39363 -1;39716 -1;40115 -1;40283 -1;41274 -1;41411 -1;41986 -1;42040 -1;42572 -1;42692 -1;42798 -1;42845 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10785 B12672.80;19669 B12672.113;20606 B12672.82;21263 B12672.114;21359 B12672.84;29044 B12672.115;29579 B12672.86;31856 B12672.116;31998 B12672.88;29424 B12672.117;30156 B12672.90;33981 B12672.118;34298 B12672.92;37650 B12672.119;37759 B12672.94;40105 B12672.120;40274 B12672.96;32791 B12672.121;33032 B12672.98;33989 B12672.122;34307 B12672.100;39363 B12672.123;39716 B12672.102;40115 B12672.124;40283 B12672.104;41274 B12672.125;41411 B12672.106;41986 B12672.126;42040 B12672.108;42572 B12672.127;42692 B12672.110;42798 B12672.128;42845 B12672.112"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10780 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-621685) 67108864, degreeTerms% "10780 1;10784 -1;19684 -1;20613 -1;21263 -1;21359 -1;29051 -1;29588 -1;31856 -1;31998 -1;32784 -1;33025 -1;33981 -1;34298 -1;39354 -1;39706 -1;40105 -1;40274 -1;29440 -1;30165 -1;33989 -1;34307 -1;37659 -1;37768 -1;40115 -1;40283 -1;41284 -1;41420 -1;41986 -1;42040 -1;42583 -1;42703 -1;42798 -1;42845 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10784 B12672.80;19684 B12672.129;20613 B12672.83;21263 B12672.114;21359 B12672.84;29051 B12672.130;29588 B12672.87;31856 B12672.116;31998 B12672.88;32784 B12672.131;33025 B12672.91;33981 B12672.118;34298 B12672.92;39354 B12672.132;39706 B12672.95;40105 B12672.120;40274 B12672.96;29440 B12672.133;30165 B12672.99;33989 B12672.122;34307 B12672.100;37659 B12672.134;37768 B12672.103;40115 B12672.124;40283 B12672.104;41284 B12672.135;41420 B12672.107;41986 B12672.126;42040 B12672.108;42583 B12672.136;42703 B12672.111;42798 B12672.128;42845 B12672.112"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10780 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-696337) 33554432, degreeTerms% "10780 1;10783 -1;26470 -1;27380 -1;29044 -1;29579 -1;29051 -1;29588 -1;31856 -1;31998 -1;37135 -1;37446 -1;37650 -1;37759 -1;39354 -1;39706 -1;40105 -1;40274 -1;37162 -1;37455 -1;39363 -1;39716 -1;37659 -1;37768 -1;40115 -1;40283 -1;42234 -1;42294 -1;42572 -1;42692 -1;42583 -1;42703 -1;42798 -1;42845 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10783 B12672.80;26470 B12672.153;27380 B12672.85;29044 B12672.115;29579 B12672.86;29051 B12672.130;29588 B12672.87;31856 B12672.116;31998 B12672.88;37135 B12672.138;37446 B12672.93;37650 B12672.119;37759 B12672.94;39354 B12672.132;39706 B12672.95;40105 B12672.120;40274 B12672.96;37162 B12672.139;37455 B12672.101;39363 B12672.123;39716 B12672.102;37659 B12672.134;37768 B12672.103;40115 B12672.124;40283 B12672.104;42234 B12672.140;42294 B12672.109;42572 B12672.127;42692 B12672.110;42583 B12672.136;42703 B12672.111;42798 B12672.128;42845 B12672.112"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10780 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-346309) 16777216, degreeTerms% "10780 1;10782 -1;28200 -1;28852 -1;29424 -1;30156 -1;32784 -1;33025 -1;33981 -1;34298 -1;37135 -1;37446 -1;37650 -1;37759 -1;39354 -1;39706 -1;40105 -1;40274 -1;40920 -1;41080 -1;41274 -1;41411 -1;41284 -1;41420 -1;41986 -1;42040 -1;42234 -1;42294 -1;42572 -1;42692 -1;42583 -1;42703 -1;42798 -1;42845 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10782 B12672.80;28200 B12672.141;28852 B12672.89;29424 B12672.117;30156 B12672.90;32784 B12672.131;33025 B12672.91;33981 B12672.118;34298 B12672.92;37135 B12672.138;37446 B12672.93;37650 B12672.119;37759 B12672.94;39354 B12672.132;39706 B12672.95;40105 B12672.120;40274 B12672.96;40920 B12672.142;41080 B12672.105;41274 B12672.125;41411 B12672.106;41284 B12672.135;41420 B12672.107;41986 B12672.126;42040 B12672.108;42234 B12672.140;42294 B12672.109;42572 B12672.127;42692 B12672.110;42583 B12672.136;42703 B12672.111;42798 B12672.128;42845 B12672.112"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10780 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1223051) 67108864, degreeTerms% "10780 1;10781 -1;28215 -1;28869 -1;32791 -1;33032 -1;29440 -1;30165 -1;33989 -1;34307 -1;37162 -1;37455 -1;39363 -1;39716 -1;37659 -1;37768 -1;40115 -1;40283 -1;40920 -1;41080 -1;41274 -1;41411 -1;41284 -1;41420 -1;41986 -1;42040 -1;42234 -1;42294 -1;42572 -1;42692 -1;42583 -1;42703 -1;42798 -1;42845 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10781 B12672.80;28215 B12672.143;28869 B12672.97;32791 B12672.121;33032 B12672.98;29440 B12672.133;30165 B12672.99;33989 B12672.122;34307 B12672.100;37162 B12672.139;37455 B12672.101;39363 B12672.123;39716 B12672.102;37659 B12672.134;37768 B12672.103;40115 B12672.124;40283 B12672.104;40920 B12672.142;41080 B12672.105;41274 B12672.125;41411 B12672.106;41284 B12672.135;41420 B12672.107;41986 B12672.126;42040 B12672.108;42234 B12672.140;42294 B12672.109;42572 B12672.127;42692 B12672.110;42583 B12672.136;42703 B12672.111;42798 B12672.128;42845 B12672.112"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10787 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-147485) 8388608, degreeTerms% "10787 1;10793 -1;18801 -1;20607 -1;20614 -1;21360 -1;27381 -1;29580 -1;29590 -1;31999 -1;28850 -1;30155 -1;33024 -1;34297 -1;37447 -1;37760 -1;39707 -1;40275 -1;28870 -1;33033 -1;30166 -1;34308 -1;37456 -1;39717 -1;37769 -1;40284 -1;41079 -1;41410 -1;41419 -1;42039 -1;42295 -1;42693 -1;42704 -1;42846 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10793 B12672.80;18801 B12672.81;20607 B12672.82;20614 B12672.83;21360 B12672.84;27381 B12672.85;29580 B12672.86;29590 B12672.87;31999 B12672.88;28850 B12672.89;30155 B12672.90;33024 B12672.91;34297 B12672.92;37447 B12672.93;37760 B12672.94;39707 B12672.95;40275 B12672.96;28870 B12672.97;33033 B12672.98;30166 B12672.99;34308 B12672.100;37456 B12672.101;39717 B12672.102;37769 B12672.103;40284 B12672.104;41079 B12672.105;41410 B12672.106;41419 B12672.107;42039 B12672.108;42295 B12672.109;42693 B12672.110;42704 B12672.111;42846 B12672.112"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12800
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12816

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10787 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-594059) 33554432, degreeTerms% "10787 1;10792 -1;19670 -1;20607 -1;21264 -1;21360 -1;29045 -1;29580 -1;31858 -1;31999 -1;29422 -1;30155 -1;33980 -1;34297 -1;37651 -1;37760 -1;40106 -1;40275 -1;32792 -1;33033 -1;33990 -1;34308 -1;39364 -1;39717 -1;40116 -1;40284 -1;41273 -1;41410 -1;41985 -1;42039 -1;42573 -1;42693 -1;42799 -1;42846 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10792 B12672.80;19670 B12672.113;20607 B12672.82;21264 B12672.149;21360 B12672.84;29045 B12672.115;29580 B12672.86;31858 B12672.116;31999 B12672.88;29422 B12672.117;30155 B12672.90;33980 B12672.151;34297 B12672.92;37651 B12672.119;37760 B12672.94;40106 B12672.120;40275 B12672.96;32792 B12672.121;33033 B12672.98;33990 B12672.122;34308 B12672.100;39364 B12672.123;39717 B12672.102;40116 B12672.124;40284 B12672.104;41273 B12672.125;41410 B12672.106;41985 B12672.126;42039 B12672.108;42573 B12672.127;42693 B12672.110;42799 B12672.128;42846 B12672.112"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10787 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1287441) 67108864, degreeTerms% "10787 1;10791 -1;19692 -1;20614 -1;21264 -1;21360 -1;29053 -1;29590 -1;31858 -1;31999 -1;32782 -1;33024 -1;33980 -1;34297 -1;39355 -1;39707 -1;40106 -1;40275 -1;29457 -1;30166 -1;33990 -1;34308 -1;37660 -1;37769 -1;40116 -1;40284 -1;41283 -1;41419 -1;41985 -1;42039 -1;42584 -1;42704 -1;42799 -1;42846 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10791 B12672.80;19692 B12672.129;20614 B12672.83;21264 B12672.149;21360 B12672.84;29053 B12672.130;29590 B12672.87;31858 B12672.116;31999 B12672.88;32782 B12672.131;33024 B12672.91;33980 B12672.151;34297 B12672.92;39355 B12672.132;39707 B12672.95;40106 B12672.120;40275 B12672.96;29457 B12672.133;30166 B12672.99;33990 B12672.122;34308 B12672.100;37660 B12672.134;37769 B12672.103;40116 B12672.124;40284 B12672.104;41283 B12672.135;41419 B12672.107;41985 B12672.126;42039 B12672.108;42584 B12672.136;42704 B12672.111;42799 B12672.128;42846 B12672.112"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10787 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-208687) 8388608, degreeTerms% "10787 1;10790 -1;26487 -1;27381 -1;29045 -1;29580 -1;29053 -1;29590 -1;31858 -1;31999 -1;37137 -1;37447 -1;37651 -1;37760 -1;39355 -1;39707 -1;40106 -1;40275 -1;37164 -1;37456 -1;39364 -1;39717 -1;37660 -1;37769 -1;40116 -1;40284 -1;42235 -1;42295 -1;42573 -1;42693 -1;42584 -1;42704 -1;42799 -1;42846 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10790 B12672.80;26487 B12672.137;27381 B12672.85;29045 B12672.115;29580 B12672.86;29053 B12672.130;29590 B12672.87;31858 B12672.116;31999 B12672.88;37137 B12672.138;37447 B12672.93;37651 B12672.119;37760 B12672.94;39355 B12672.132;39707 B12672.95;40106 B12672.120;40275 B12672.96;37164 B12672.139;37456 B12672.101;39364 B12672.123;39717 B12672.102;37660 B12672.134;37769 B12672.103;40116 B12672.124;40284 B12672.104;42235 B12672.140;42295 B12672.109;42573 B12672.127;42693 B12672.110;42584 B12672.136;42704 B12672.111;42799 B12672.128;42846 B12672.112"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10787 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-951385) 67108864, degreeTerms% "10787 1;10789 -1;28198 -1;28850 -1;29422 -1;30155 -1;32782 -1;33024 -1;33980 -1;34297 -1;37137 -1;37447 -1;37651 -1;37760 -1;39355 -1;39707 -1;40106 -1;40275 -1;40919 -1;41079 -1;41273 -1;41410 -1;41283 -1;41419 -1;41985 -1;42039 -1;42235 -1;42295 -1;42573 -1;42693 -1;42584 -1;42704 -1;42799 -1;42846 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10789 B12672.80;28198 B12672.141;28850 B12672.89;29422 B12672.117;30155 B12672.90;32782 B12672.131;33024 B12672.91;33980 B12672.151;34297 B12672.92;37137 B12672.138;37447 B12672.93;37651 B12672.119;37760 B12672.94;39355 B12672.132;39707 B12672.95;40106 B12672.120;40275 B12672.96;40919 B12672.142;41079 B12672.105;41273 B12672.125;41410 B12672.106;41283 B12672.135;41419 B12672.107;41985 B12672.126;42039 B12672.108;42235 B12672.140;42295 B12672.109;42573 B12672.127;42693 B12672.110;42584 B12672.136;42704 B12672.111;42799 B12672.128;42846 B12672.112"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10787 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-454793) 33554432, degreeTerms% "10787 1;10788 -1;28216 -1;28870 -1;32792 -1;33033 -1;29457 -1;30166 -1;33990 -1;34308 -1;37164 -1;37456 -1;39364 -1;39717 -1;37660 -1;37769 -1;40116 -1;40284 -1;40919 -1;41079 -1;41273 -1;41410 -1;41283 -1;41419 -1;41985 -1;42039 -1;42235 -1;42295 -1;42573 -1;42693 -1;42584 -1;42704 -1;42799 -1;42846 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10788 B12672.80;28216 B12672.143;28870 B12672.97;32792 B12672.121;33033 B12672.98;29457 B12672.133;30166 B12672.99;33990 B12672.122;34308 B12672.100;37164 B12672.139;37456 B12672.101;39364 B12672.123;39717 B12672.102;37660 B12672.134;37769 B12672.103;40116 B12672.124;40284 B12672.104;40919 B12672.142;41079 B12672.105;41273 B12672.125;41410 B12672.106;41283 B12672.135;41419 B12672.107;41985 B12672.126;42039 B12672.108;42235 B12672.140;42295 B12672.109;42573 B12672.127;42693 B12672.110;42584 B12672.136;42704 B12672.111;42799 B12672.128;42846 B12672.112"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10794 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-893441) 67108864, degreeTerms% "10794 1;10798 -1;18802 -1;20617 -2;21361 -1;27374 -1;29594 -2;32001 -1;28874 -2;30191 -2;33048 -2;34336 -2;37449 -2;37774 -2;39735 -2;40290 -2;41100 -1;41431 -2;42041 -1;42296 -1;42707 -2;42847 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10798 B12672.144;18802 B12672.81;20617 B12672.82;20617 B12672.83;21361 B12672.84;27374 B12672.154;29594 B12672.86;29594 B12672.87;32001 B12672.88;28874 B12672.89;30191 B12672.90;33048 B12672.91;34336 B12672.92;37449 B12672.146;37774 B12672.94;39735 B12672.95;40290 B12672.96;28874 B12672.97;33048 B12672.98;30191 B12672.99;34336 B12672.100;37449 B12672.155;39735 B12672.102;37774 B12672.103;40290 B12672.104;41100 B12672.105;41431 B12672.147;41431 B12672.156;42041 B12672.157;42296 B12672.109;42707 B12672.110;42707 B12672.111;42847 B12672.112"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10794 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-311657) 33554432, degreeTerms% "10794 1;10797 -1;19711 -1;20617 -1;21265 -1;21361 -1;29057 -1;29594 -1;31860 -1;32001 -1;29476 -1;30191 -1;34005 -2;34336 -2;37665 -1;37774 -1;40122 -2;40290 -2;32807 -1;33048 -1;39370 -1;39735 -1;41310 -1;41431 -1;42001 -1;42041 -1;42587 -1;42707 -1;42800 -1;42847 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10797 B12672.144;19711 B12672.113;20617 B12672.82;21265 B12672.114;21361 B12672.84;29057 B12672.115;29594 B12672.86;31860 B12672.116;32001 B12672.88;29476 B12672.117;30191 B12672.90;34005 B12672.118;34336 B12672.92;37665 B12672.119;37774 B12672.94;40122 B12672.120;40290 B12672.96;32807 B12672.121;33048 B12672.98;34005 B12672.122;34336 B12672.100;39370 B12672.123;39735 B12672.102;40122 B12672.124;40290 B12672.104;41310 B12672.125;41431 B12672.147;42001 B12672.126;42041 B12672.157;42587 B12672.127;42707 B12672.110;42800 B12672.128;42847 B12672.112"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10794 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-311657) 33554432, degreeTerms% "10794 1;10797 -1;19711 -1;20617 -1;21265 -1;21361 -1;29057 -1;29594 -1;31860 -1;32001 -1;32807 -1;33048 -1;34005 -2;34336 -2;39370 -1;39735 -1;40122 -2;40290 -2;29476 -1;30191 -1;37665 -1;37774 -1;41310 -1;41431 -1;42001 -1;42041 -1;42587 -1;42707 -1;42800 -1;42847 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10797 B12672.144;19711 B12672.113;20617 B12672.82;21265 B12672.114;21361 B12672.84;29057 B12672.115;29594 B12672.86;31860 B12672.116;32001 B12672.88;29476 B12672.117;30191 B12672.90;34005 B12672.118;34336 B12672.92;37665 B12672.119;37774 B12672.94;40122 B12672.120;40290 B12672.96;32807 B12672.121;33048 B12672.98;34005 B12672.122;34336 B12672.100;39370 B12672.123;39735 B12672.102;40122 B12672.124;40290 B12672.104;41310 B12672.125;41431 B12672.147;42001 B12672.126;42041 B12672.157;42587 B12672.127;42707 B12672.110;42800 B12672.128;42847 B12672.112"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10794 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-114357) 8388608, degreeTerms% "10794 1;10796 -1;26459 -1;27374 -1;29057 -2;29594 -2;31860 -1;32001 -1;37139 -2;37449 -2;37665 -2;37774 -2;39370 -2;39735 -2;40122 -2;40290 -2;42236 -1;42296 -1;42587 -2;42707 -2;42800 -1;42847 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10796 B12672.144;26459 B12672.137;27374 B12672.154;29057 B12672.115;29594 B12672.86;29057 B12672.130;29594 B12672.87;31860 B12672.116;32001 B12672.88;37139 B12672.138;37449 B12672.146;37665 B12672.119;37774 B12672.94;39370 B12672.132;39735 B12672.95;40122 B12672.120;40290 B12672.96;37139 B12672.139;37449 B12672.155;39370 B12672.123;39735 B12672.102;37665 B12672.134;37774 B12672.103;40122 B12672.124;40290 B12672.104;42236 B12672.140;42296 B12672.109;42587 B12672.127;42707 B12672.110;42587 B12672.136;42707 B12672.111;42800 B12672.128;42847 B12672.112"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10794 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-107335) 8388608, degreeTerms% "10794 1;10795 -1;28220 -1;28874 -1;29476 -1;30191 -1;32807 -1;33048 -1;34005 -1;34336 -1;37139 -1;37449 -1;37665 -1;37774 -1;39370 -1;39735 -1;40122 -1;40290 -1;40933 -1;41100 -1;41310 -2;41431 -2;42001 -1;42041 -1;42236 -1;42296 -1;42587 -2;42707 -2;42800 -1;42847 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10795 B12672.144;28220 B12672.141;28874 B12672.89;29476 B12672.117;30191 B12672.90;32807 B12672.131;33048 B12672.91;34005 B12672.118;34336 B12672.92;37139 B12672.138;37449 B12672.146;37665 B12672.119;37774 B12672.94;39370 B12672.132;39735 B12672.95;40122 B12672.120;40290 B12672.96;40933 B12672.142;41100 B12672.105;41310 B12672.125;41431 B12672.147;41310 B12672.135;41431 B12672.156;42001 B12672.126;42041 B12672.157;42236 B12672.140;42296 B12672.109;42587 B12672.127;42707 B12672.110;42587 B12672.136;42707 B12672.111;42800 B12672.128;42847 B12672.112"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10794 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-107335) 8388608, degreeTerms% "10794 1;10795 -1;28220 -1;28874 -1;32807 -1;33048 -1;29476 -1;30191 -1;34005 -1;34336 -1;37139 -1;37449 -1;39370 -1;39735 -1;37665 -1;37774 -1;40122 -1;40290 -1;40933 -1;41100 -1;41310 -2;41431 -2;42001 -1;42041 -1;42236 -1;42296 -1;42587 -2;42707 -2;42800 -1;42847 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10795 B12672.144;28220 B12672.141;28874 B12672.89;29476 B12672.117;30191 B12672.90;32807 B12672.131;33048 B12672.91;34005 B12672.118;34336 B12672.92;37139 B12672.138;37449 B12672.146;37665 B12672.119;37774 B12672.94;39370 B12672.132;39735 B12672.95;40122 B12672.120;40290 B12672.96;40933 B12672.142;41100 B12672.105;41310 B12672.125;41431 B12672.147;41310 B12672.135;41431 B12672.156;42001 B12672.126;42041 B12672.157;42236 B12672.140;42296 B12672.109;42587 B12672.127;42707 B12672.110;42587 B12672.136;42707 B12672.111;42800 B12672.128;42847 B12672.112"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10799 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-918835) 67108864, degreeTerms% "10799 1;10805 -1;18803 -1;20618 -1;20619 -1;21363 -1;27376 -1;29596 -1;29597 -1;32003 -1;28855 -1;30172 -1;33039 -1;34326 -1;37450 -1;37775 -1;39736 -1;40291 -1;28876 -1;33049 -1;30192 -1;34337 -1;37453 -1;39737 -1;37776 -1;40292 -1;41092 -1;41426 -1;41432 -1;42042 -1;42297 -1;42708 -1;42709 -1;42848 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10805 B12672.80;18803 B12672.81;20618 B12672.82;20619 B12672.83;21363 B12672.84;27376 B12672.154;29596 B12672.86;29597 B12672.87;32003 B12672.88;28855 B12672.89;30172 B12672.90;33039 B12672.91;34326 B12672.92;37450 B12672.146;37775 B12672.94;39736 B12672.95;40291 B12672.96;28876 B12672.97;33049 B12672.98;30192 B12672.99;34337 B12672.100;37453 B12672.155;39737 B12672.102;37776 B12672.103;40292 B12672.104;41092 B12672.105;41426 B12672.147;41432 B12672.107;42042 B12672.148;42297 B12672.109;42708 B12672.110;42709 B12672.111;42848 B12672.112"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10799 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-814057) 67108864, degreeTerms% "10799 1;10804 -1;19712 -1;20618 -1;21266 -1;21363 -1;29058 -1;29596 -1;31861 -1;32003 -1;29465 -1;30172 -1;33996 -1;34326 -1;37666 -1;37775 -1;40123 -1;40291 -1;32808 -1;33049 -1;34006 -1;34337 -1;39372 -1;39737 -1;40124 -1;40292 -1;41291 -1;41426 -1;41991 -1;42042 -1;42588 -1;42708 -1;42801 -1;42848 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10804 B12672.80;19712 B12672.113;20618 B12672.82;21266 B12672.114;21363 B12672.84;29058 B12672.115;29596 B12672.86;31861 B12672.116;32003 B12672.88;29465 B12672.117;30172 B12672.90;33996 B12672.118;34326 B12672.92;37666 B12672.119;37775 B12672.94;40123 B12672.120;40291 B12672.96;32808 B12672.121;33049 B12672.98;34006 B12672.122;34337 B12672.100;39372 B12672.123;39737 B12672.102;40124 B12672.124;40292 B12672.104;41291 B12672.125;41426 B12672.147;41991 B12672.126;42042 B12672.148;42588 B12672.127;42708 B12672.110;42801 B12672.128;42848 B12672.112"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10799 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-637785) 67108864, degreeTerms% "10799 1;10803 -1;19713 -1;20619 -1;21266 -1;21363 -1;29059 -1;29597 -1;31861 -1;32003 -1;32798 -1;33039 -1;33996 -1;34326 -1;39371 -1;39736 -1;40123 -1;40291 -1;29477 -1;30192 -1;34006 -1;34337 -1;37667 -1;37776 -1;40124 -1;40292 -1;41301 -1;41432 -1;41991 -1;42042 -1;42589 -1;42709 -1;42801 -1;42848 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10803 B12672.80;19713 B12672.129;20619 B12672.83;21266 B12672.114;21363 B12672.84;29059 B12672.130;29597 B12672.87;31861 B12672.116;32003 B12672.88;32798 B12672.131;33039 B12672.91;33996 B12672.118;34326 B12672.92;39371 B12672.132;39736 B12672.95;40123 B12672.120;40291 B12672.96;29477 B12672.133;30192 B12672.99;34006 B12672.122;34337 B12672.100;37667 B12672.134;37776 B12672.103;40124 B12672.124;40292 B12672.104;41301 B12672.135;41432 B12672.107;41991 B12672.126;42042 B12672.148;42589 B12672.136;42709 B12672.111;42801 B12672.128;42848 B12672.112"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10799 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-866659) 67108864, degreeTerms% "10799 1;10802 -1;26463 -1;27376 -1;29058 -1;29596 -1;29059 -1;29597 -1;31861 -1;32003 -1;37140 -1;37450 -1;37666 -1;37775 -1;39371 -1;39736 -1;40123 -1;40291 -1;37142 -1;37453 -1;39372 -1;39737 -1;37667 -1;37776 -1;40124 -1;40292 -1;42237 -1;42297 -1;42588 -1;42708 -1;42589 -1;42709 -1;42801 -1;42848 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10802 B12672.80;26463 B12672.137;27376 B12672.154;29058 B12672.115;29596 B12672.86;29059 B12672.130;29597 B12672.87;31861 B12672.116;32003 B12672.88;37140 B12672.138;37450 B12672.146;37666 B12672.119;37775 B12672.94;39371 B12672.132;39736 B12672.95;40123 B12672.120;40291 B12672.96;37142 B12672.139;37453 B12672.155;39372 B12672.123;39737 B12672.102;37667 B12672.134;37776 B12672.103;40124 B12672.124;40292 B12672.104;42237 B12672.140;42297 B12672.109;42588 B12672.127;42708 B12672.110;42589 B12672.136;42709 B12672.111;42801 B12672.128;42848 B12672.112"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10799 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-550003) 67108864, degreeTerms% "10799 1;10801 -1;28203 -1;28855 -1;29465 -1;30172 -1;32798 -1;33039 -1;33996 -1;34326 -1;37140 -1;37450 -1;37666 -1;37775 -1;39371 -1;39736 -1;40123 -1;40291 -1;40925 -1;41092 -1;41291 -1;41426 -1;41301 -1;41432 -1;41991 -1;42042 -1;42237 -1;42297 -1;42588 -1;42708 -1;42589 -1;42709 -1;42801 -1;42848 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10801 B12672.80;28203 B12672.141;28855 B12672.89;29465 B12672.117;30172 B12672.90;32798 B12672.131;33039 B12672.91;33996 B12672.118;34326 B12672.92;37140 B12672.138;37450 B12672.146;37666 B12672.119;37775 B12672.94;39371 B12672.132;39736 B12672.95;40123 B12672.120;40291 B12672.96;40925 B12672.142;41092 B12672.105;41291 B12672.125;41426 B12672.147;41301 B12672.135;41432 B12672.107;41991 B12672.126;42042 B12672.148;42237 B12672.140;42297 B12672.109;42588 B12672.127;42708 B12672.110;42589 B12672.136;42709 B12672.111;42801 B12672.128;42848 B12672.112"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12816
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12832

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10799 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-280913) 67108864, degreeTerms% "10799 1;10800 -1;28221 -1;28876 -1;32808 -1;33049 -1;29477 -1;30192 -1;34006 -1;34337 -1;37142 -1;37453 -1;39372 -1;39737 -1;37667 -1;37776 -1;40124 -1;40292 -1;40925 -1;41092 -1;41291 -1;41426 -1;41301 -1;41432 -1;41991 -1;42042 -1;42237 -1;42297 -1;42588 -1;42708 -1;42589 -1;42709 -1;42801 -1;42848 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10800 B12672.80;28221 B12672.143;28876 B12672.97;32808 B12672.121;33049 B12672.98;29477 B12672.133;30192 B12672.99;34006 B12672.122;34337 B12672.100;37142 B12672.139;37453 B12672.155;39372 B12672.123;39737 B12672.102;37667 B12672.134;37776 B12672.103;40124 B12672.124;40292 B12672.104;40925 B12672.142;41092 B12672.105;41291 B12672.125;41426 B12672.147;41301 B12672.135;41432 B12672.107;41991 B12672.126;42042 B12672.148;42237 B12672.140;42297 B12672.109;42588 B12672.127;42708 B12672.110;42589 B12672.136;42709 B12672.111;42801 B12672.128;42848 B12672.112"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10806 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-3181453) 67108864, degreeTerms% "10806 1;10810 -1;18805 -1;20620 -2;21364 -1;27380 -1;29598 -2;32004 -1;28877 -2;30193 -2;33050 -2;34338 -2;37455 -2;37777 -2;39738 -2;40293 -2;41101 -1;41434 -2;42045 -1;42300 -1;42714 -2;42851 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10810 B12672.144;18805 B12672.81;20620 B12672.82;20620 B12672.83;21364 B12672.84;27380 B12672.154;29598 B12672.86;29598 B12672.87;32004 B12672.88;28877 B12672.89;30193 B12672.90;33050 B12672.91;34338 B12672.92;37455 B12672.146;37777 B12672.94;39738 B12672.95;40293 B12672.96;28877 B12672.97;33050 B12672.98;30193 B12672.99;34338 B12672.100;37455 B12672.155;39738 B12672.102;37777 B12672.103;40293 B12672.104;41101 B12672.105;41434 B12672.147;41434 B12672.156;42045 B12672.157;42300 B12672.109;42714 B12672.110;42714 B12672.111;42851 B12672.112"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10806 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-876761) 33554432, degreeTerms% "10806 1;10809 -1;19676 -1;20620 -1;21263 -1;21364 -1;29060 -1;29598 -1;31862 -1;32004 -1;29431 -1;30193 -1;33989 -2;34338 -2;37668 -1;37777 -1;40125 -2;40293 -2;32809 -1;33050 -1;39373 -1;39738 -1;41311 -1;41434 -1;42002 -1;42045 -1;42594 -1;42714 -1;42804 -1;42851 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10809 B12672.144;19676 B12672.113;20620 B12672.82;21263 B12672.158;21364 B12672.84;29060 B12672.115;29598 B12672.86;31862 B12672.116;32004 B12672.88;29431 B12672.117;30193 B12672.90;33989 B12672.151;34338 B12672.92;37668 B12672.119;37777 B12672.94;40125 B12672.120;40293 B12672.96;32809 B12672.121;33050 B12672.98;33989 B12672.159;34338 B12672.100;39373 B12672.123;39738 B12672.102;40125 B12672.124;40293 B12672.104;41311 B12672.125;41434 B12672.147;42002 B12672.126;42045 B12672.157;42594 B12672.127;42714 B12672.110;42804 B12672.128;42851 B12672.112"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10806 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-876761) 33554432, degreeTerms% "10806 1;10809 -1;19676 -1;20620 -1;21263 -1;21364 -1;29060 -1;29598 -1;31862 -1;32004 -1;32809 -1;33050 -1;33989 -2;34338 -2;39373 -1;39738 -1;40125 -2;40293 -2;29431 -1;30193 -1;37668 -1;37777 -1;41311 -1;41434 -1;42002 -1;42045 -1;42594 -1;42714 -1;42804 -1;42851 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10809 B12672.144;19676 B12672.113;20620 B12672.82;21263 B12672.158;21364 B12672.84;29060 B12672.115;29598 B12672.86;31862 B12672.116;32004 B12672.88;29431 B12672.117;30193 B12672.90;33989 B12672.151;34338 B12672.92;37668 B12672.119;37777 B12672.94;40125 B12672.120;40293 B12672.96;32809 B12672.121;33050 B12672.98;33989 B12672.159;34338 B12672.100;39373 B12672.123;39738 B12672.102;40125 B12672.124;40293 B12672.104;41311 B12672.125;41434 B12672.147;42002 B12672.126;42045 B12672.157;42594 B12672.127;42714 B12672.110;42804 B12672.128;42851 B12672.112"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10806 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-172691) 33554432, degreeTerms% "10806 1;10808 -1;26464 -1;27380 -1;29060 -2;29598 -2;31862 -1;32004 -1;37144 -2;37455 -2;37668 -2;37777 -2;39373 -2;39738 -2;40125 -2;40293 -2;42240 -1;42300 -1;42594 -2;42714 -2;42804 -1;42851 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10808 B12672.144;26464 B12672.137;27380 B12672.154;29060 B12672.115;29598 B12672.86;29060 B12672.130;29598 B12672.87;31862 B12672.116;32004 B12672.88;37144 B12672.138;37455 B12672.146;37668 B12672.119;37777 B12672.94;39373 B12672.132;39738 B12672.95;40125 B12672.120;40293 B12672.96;37144 B12672.139;37455 B12672.155;39373 B12672.123;39738 B12672.102;37668 B12672.134;37777 B12672.103;40125 B12672.124;40293 B12672.104;42240 B12672.140;42300 B12672.109;42594 B12672.127;42714 B12672.110;42594 B12672.136;42714 B12672.111;42804 B12672.128;42851 B12672.112"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10806 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-4096451) 67108864, degreeTerms% "10806 1;10807 -1;28222 -1;28877 -1;29431 -1;30193 -1;32809 -1;33050 -1;33989 -1;34338 -1;37144 -1;37455 -1;37668 -1;37777 -1;39373 -1;39738 -1;40125 -1;40293 -1;40934 -1;41101 -1;41311 -2;41434 -2;42002 -1;42045 -1;42240 -1;42300 -1;42594 -2;42714 -2;42804 -1;42851 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10807 B12672.144;28222 B12672.141;28877 B12672.89;29431 B12672.117;30193 B12672.90;32809 B12672.131;33050 B12672.91;33989 B12672.151;34338 B12672.92;37144 B12672.138;37455 B12672.146;37668 B12672.119;37777 B12672.94;39373 B12672.132;39738 B12672.95;40125 B12672.120;40293 B12672.96;40934 B12672.142;41101 B12672.105;41311 B12672.125;41434 B12672.147;41311 B12672.135;41434 B12672.156;42002 B12672.126;42045 B12672.157;42240 B12672.140;42300 B12672.109;42594 B12672.127;42714 B12672.110;42594 B12672.136;42714 B12672.111;42804 B12672.128;42851 B12672.112"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10806 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-4096451) 67108864, degreeTerms% "10806 1;10807 -1;28222 -1;28877 -1;32809 -1;33050 -1;29431 -1;30193 -1;33989 -1;34338 -1;37144 -1;37455 -1;39373 -1;39738 -1;37668 -1;37777 -1;40125 -1;40293 -1;40934 -1;41101 -1;41311 -2;41434 -2;42002 -1;42045 -1;42240 -1;42300 -1;42594 -2;42714 -2;42804 -1;42851 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10807 B12672.144;28222 B12672.141;28877 B12672.89;29431 B12672.117;30193 B12672.90;32809 B12672.131;33050 B12672.91;33989 B12672.151;34338 B12672.92;37144 B12672.138;37455 B12672.146;37668 B12672.119;37777 B12672.94;39373 B12672.132;39738 B12672.95;40125 B12672.120;40293 B12672.96;40934 B12672.142;41101 B12672.105;41311 B12672.125;41434 B12672.147;41311 B12672.135;41434 B12672.156;42002 B12672.126;42045 B12672.157;42240 B12672.140;42300 B12672.109;42594 B12672.127;42714 B12672.110;42594 B12672.136;42714 B12672.111;42804 B12672.128;42851 B12672.112"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10811 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1158215) 67108864, degreeTerms% "10811 1;10817 -1;18806 -1;20621 -1;20623 -1;21365 -1;27378 -1;29599 -1;29602 -1;32005 -1;28878 -1;30195 -1;33051 -1;34340 -1;37454 -1;37778 -1;39739 -1;40294 -1;28882 -1;33054 -1;30198 -1;34344 -1;37457 -1;39742 -1;37780 -1;40297 -1;41103 -1;41435 -1;41440 -1;42046 -1;42301 -1;42715 -1;42717 -1;42852 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10817 B12672.80;18806 B12672.81;20621 B12672.82;20623 B12672.83;21365 B12672.84;27378 B12672.154;29599 B12672.86;29602 B12672.87;32005 B12672.88;28878 B12672.89;30195 B12672.90;33051 B12672.91;34340 B12672.92;37454 B12672.146;37778 B12672.94;39739 B12672.95;40294 B12672.96;28882 B12672.97;33054 B12672.98;30198 B12672.99;34344 B12672.100;37457 B12672.155;39742 B12672.102;37780 B12672.103;40297 B12672.104;41103 B12672.105;41435 B12672.147;41440 B12672.156;42046 B12672.157;42301 B12672.109;42715 B12672.110;42717 B12672.111;42852 B12672.112"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10811 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1417737) 67108864, degreeTerms% "10811 1;10816 -1;19685 -1;20621 -1;21267 -1;21365 -1;29050 -1;29599 -1;31863 -1;32005 -1;29441 -1;30195 -1;34007 -1;34340 -1;37657 -1;37778 -1;40127 -1;40294 -1;32814 -1;33054 -1;34011 -1;34344 -1;39377 -1;39742 -1;40130 -1;40297 -1;41314 -1;41435 -1;42005 -1;42046 -1;42595 -1;42715 -1;42805 -1;42852 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10816 B12672.80;19685 B12672.113;20621 B12672.82;21267 B12672.114;21365 B12672.84;29050 B12672.150;29599 B12672.86;31863 B12672.116;32005 B12672.88;29441 B12672.117;30195 B12672.90;34007 B12672.118;34340 B12672.92;37657 B12672.152;37778 B12672.94;40127 B12672.120;40294 B12672.96;32814 B12672.121;33054 B12672.98;34011 B12672.122;34344 B12672.100;39377 B12672.123;39742 B12672.102;40130 B12672.124;40297 B12672.104;41314 B12672.125;41435 B12672.147;42005 B12672.126;42046 B12672.157;42595 B12672.127;42715 B12672.110;42805 B12672.128;42852 B12672.112"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10811 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1846669) 67108864, degreeTerms% "10811 1;10815 -1;19714 -1;20623 -1;21267 -1;21365 -1;29063 -1;29602 -1;31863 -1;32005 -1;32810 -1;33051 -1;34007 -1;34340 -1;39374 -1;39739 -1;40127 -1;40294 -1;29480 -1;30198 -1;34011 -1;34344 -1;37671 -1;37780 -1;40130 -1;40297 -1;41316 -1;41440 -1;42005 -1;42046 -1;42597 -1;42717 -1;42805 -1;42852 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10815 B12672.80;19714 B12672.129;20623 B12672.83;21267 B12672.114;21365 B12672.84;29063 B12672.130;29602 B12672.87;31863 B12672.116;32005 B12672.88;32810 B12672.131;33051 B12672.91;34007 B12672.118;34340 B12672.92;39374 B12672.132;39739 B12672.95;40127 B12672.120;40294 B12672.96;29480 B12672.133;30198 B12672.99;34011 B12672.122;34344 B12672.100;37671 B12672.134;37780 B12672.103;40130 B12672.124;40297 B12672.104;41316 B12672.135;41440 B12672.156;42005 B12672.126;42046 B12672.157;42597 B12672.136;42717 B12672.111;42805 B12672.128;42852 B12672.112"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10811 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-14517) 1048576, degreeTerms% "10811 1;10814 -1;26460 -1;27378 -1;29050 -1;29599 -1;29063 -1;29602 -1;31863 -1;32005 -1;37143 -1;37454 -1;37657 -1;37778 -1;39374 -1;39739 -1;40127 -1;40294 -1;37146 -1;37457 -1;39377 -1;39742 -1;37671 -1;37780 -1;40130 -1;40297 -1;42241 -1;42301 -1;42595 -1;42715 -1;42597 -1;42717 -1;42805 -1;42852 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10814 B12672.80;26460 B12672.137;27378 B12672.154;29050 B12672.150;29599 B12672.86;29063 B12672.130;29602 B12672.87;31863 B12672.116;32005 B12672.88;37143 B12672.138;37454 B12672.146;37657 B12672.152;37778 B12672.94;39374 B12672.132;39739 B12672.95;40127 B12672.120;40294 B12672.96;37146 B12672.139;37457 B12672.155;39377 B12672.123;39742 B12672.102;37671 B12672.134;37780 B12672.103;40130 B12672.124;40297 B12672.104;42241 B12672.140;42301 B12672.109;42595 B12672.127;42715 B12672.110;42597 B12672.136;42717 B12672.111;42805 B12672.128;42852 B12672.112"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10811 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1499637) 67108864, degreeTerms% "10811 1;10813 -1;28223 -1;28878 -1;29441 -1;30195 -1;32810 -1;33051 -1;34007 -1;34340 -1;37143 -1;37454 -1;37657 -1;37778 -1;39374 -1;39739 -1;40127 -1;40294 -1;40936 -1;41103 -1;41314 -1;41435 -1;41316 -1;41440 -1;42005 -1;42046 -1;42241 -1;42301 -1;42595 -1;42715 -1;42597 -1;42717 -1;42805 -1;42852 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10813 B12672.80;28223 B12672.141;28878 B12672.89;29441 B12672.117;30195 B12672.90;32810 B12672.131;33051 B12672.91;34007 B12672.118;34340 B12672.92;37143 B12672.138;37454 B12672.146;37657 B12672.152;37778 B12672.94;39374 B12672.132;39739 B12672.95;40127 B12672.120;40294 B12672.96;40936 B12672.142;41103 B12672.105;41314 B12672.125;41435 B12672.147;41316 B12672.135;41440 B12672.156;42005 B12672.126;42046 B12672.157;42241 B12672.140;42301 B12672.109;42595 B12672.127;42715 B12672.110;42597 B12672.136;42717 B12672.111;42805 B12672.128;42852 B12672.112"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10811 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1463631) 67108864, degreeTerms% "10811 1;10812 -1;28227 -1;28882 -1;32814 -1;33054 -1;29480 -1;30198 -1;34011 -1;34344 -1;37146 -1;37457 -1;39377 -1;39742 -1;37671 -1;37780 -1;40130 -1;40297 -1;40936 -1;41103 -1;41314 -1;41435 -1;41316 -1;41440 -1;42005 -1;42046 -1;42241 -1;42301 -1;42595 -1;42715 -1;42597 -1;42717 -1;42805 -1;42852 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10812 B12672.80;28227 B12672.143;28882 B12672.97;32814 B12672.121;33054 B12672.98;29480 B12672.133;30198 B12672.99;34011 B12672.122;34344 B12672.100;37146 B12672.139;37457 B12672.155;39377 B12672.123;39742 B12672.102;37671 B12672.134;37780 B12672.103;40130 B12672.124;40297 B12672.104;40936 B12672.142;41103 B12672.105;41314 B12672.125;41435 B12672.147;41316 B12672.135;41440 B12672.156;42005 B12672.126;42046 B12672.157;42241 B12672.140;42301 B12672.109;42595 B12672.127;42715 B12672.110;42597 B12672.136;42717 B12672.111;42805 B12672.128;42852 B12672.112"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10818 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-3140705) 67108864, degreeTerms% "10818 1;10824 -1;18807 -1;20622 -1;20624 -1;21367 -1;27381 -1;29601 -1;29603 -1;32007 -1;28879 -1;30196 -1;33052 -1;34341 -1;37456 -1;37779 -1;39740 -1;40295 -1;28880 -1;33053 -1;30197 -1;34343 -1;37459 -1;39743 -1;37781 -1;40298 -1;41102 -1;41436 -1;41439 -1;42047 -1;42302 -1;42716 -1;42718 -1;42853 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10824 B12672.80;18807 B12672.81;20622 B12672.82;20624 B12672.83;21367 B12672.84;27381 B12672.154;29601 B12672.86;29603 B12672.87;32007 B12672.88;28879 B12672.89;30196 B12672.90;33052 B12672.91;34341 B12672.92;37456 B12672.146;37779 B12672.94;39740 B12672.95;40295 B12672.96;28880 B12672.97;33053 B12672.98;30197 B12672.99;34343 B12672.100;37459 B12672.155;39743 B12672.102;37781 B12672.103;40298 B12672.104;41102 B12672.105;41436 B12672.147;41439 B12672.156;42047 B12672.157;42302 B12672.109;42716 B12672.110;42718 B12672.111;42853 B12672.112"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10818 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1032359) 33554432, degreeTerms% "10818 1;10823 -1;19693 -1;20622 -1;21269 -1;21367 -1;29062 -1;29601 -1;31865 -1;32007 -1;29458 -1;30196 -1;34008 -1;34341 -1;37670 -1;37779 -1;40128 -1;40295 -1;32812 -1;33053 -1;34010 -1;34343 -1;39378 -1;39743 -1;40131 -1;40298 -1;41313 -1;41436 -1;42004 -1;42047 -1;42596 -1;42716 -1;42806 -1;42853 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10823 B12672.80;19693 B12672.113;20622 B12672.82;21269 B12672.114;21367 B12672.84;29062 B12672.115;29601 B12672.86;31865 B12672.116;32007 B12672.88;29458 B12672.117;30196 B12672.90;34008 B12672.118;34341 B12672.92;37670 B12672.119;37779 B12672.94;40128 B12672.120;40295 B12672.96;32812 B12672.121;33053 B12672.98;34010 B12672.122;34343 B12672.100;39378 B12672.123;39743 B12672.102;40131 B12672.124;40298 B12672.104;41313 B12672.125;41436 B12672.147;42004 B12672.126;42047 B12672.157;42596 B12672.127;42716 B12672.110;42806 B12672.128;42853 B12672.112"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10818 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2329511) 67108864, degreeTerms% "10818 1;10822 -1;19715 -1;20624 -1;21269 -1;21367 -1;29064 -1;29603 -1;31865 -1;32007 -1;32811 -1;33052 -1;34008 -1;34341 -1;39375 -1;39740 -1;40128 -1;40295 -1;29478 -1;30197 -1;34010 -1;34343 -1;37672 -1;37781 -1;40131 -1;40298 -1;41315 -1;41439 -1;42004 -1;42047 -1;42598 -1;42718 -1;42806 -1;42853 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10822 B12672.80;19715 B12672.129;20624 B12672.83;21269 B12672.114;21367 B12672.84;29064 B12672.130;29603 B12672.87;31865 B12672.116;32007 B12672.88;32811 B12672.131;33052 B12672.91;34008 B12672.118;34341 B12672.92;39375 B12672.132;39740 B12672.95;40128 B12672.120;40295 B12672.96;29478 B12672.133;30197 B12672.99;34010 B12672.122;34343 B12672.100;37672 B12672.134;37781 B12672.103;40131 B12672.124;40298 B12672.104;41315 B12672.135;41439 B12672.156;42004 B12672.126;42047 B12672.157;42598 B12672.136;42718 B12672.111;42806 B12672.128;42853 B12672.112"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12832
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12848

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10818 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-422615) 16777216, degreeTerms% "10818 1;10821 -1;26465 -1;27381 -1;29062 -1;29601 -1;29064 -1;29603 -1;31865 -1;32007 -1;37145 -1;37456 -1;37670 -1;37779 -1;39375 -1;39740 -1;40128 -1;40295 -1;37148 -1;37459 -1;39378 -1;39743 -1;37672 -1;37781 -1;40131 -1;40298 -1;42242 -1;42302 -1;42596 -1;42716 -1;42598 -1;42718 -1;42806 -1;42853 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10821 B12672.80;26465 B12672.137;27381 B12672.154;29062 B12672.115;29601 B12672.86;29064 B12672.130;29603 B12672.87;31865 B12672.116;32007 B12672.88;37145 B12672.138;37456 B12672.146;37670 B12672.119;37779 B12672.94;39375 B12672.132;39740 B12672.95;40128 B12672.120;40295 B12672.96;37148 B12672.139;37459 B12672.155;39378 B12672.123;39743 B12672.102;37672 B12672.134;37781 B12672.103;40131 B12672.124;40298 B12672.104;42242 B12672.140;42302 B12672.109;42596 B12672.127;42716 B12672.110;42598 B12672.136;42718 B12672.111;42806 B12672.128;42853 B12672.112"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10818 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1398987) 33554432, degreeTerms% "10818 1;10820 -1;28224 -1;28879 -1;29458 -1;30196 -1;32811 -1;33052 -1;34008 -1;34341 -1;37145 -1;37456 -1;37670 -1;37779 -1;39375 -1;39740 -1;40128 -1;40295 -1;40935 -1;41102 -1;41313 -1;41436 -1;41315 -1;41439 -1;42004 -1;42047 -1;42242 -1;42302 -1;42596 -1;42716 -1;42598 -1;42718 -1;42806 -1;42853 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10820 B12672.80;28224 B12672.141;28879 B12672.89;29458 B12672.117;30196 B12672.90;32811 B12672.131;33052 B12672.91;34008 B12672.118;34341 B12672.92;37145 B12672.138;37456 B12672.146;37670 B12672.119;37779 B12672.94;39375 B12672.132;39740 B12672.95;40128 B12672.120;40295 B12672.96;40935 B12672.142;41102 B12672.105;41313 B12672.125;41436 B12672.147;41315 B12672.135;41439 B12672.156;42004 B12672.126;42047 B12672.157;42242 B12672.140;42302 B12672.109;42596 B12672.127;42716 B12672.110;42598 B12672.136;42718 B12672.111;42806 B12672.128;42853 B12672.112"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10818 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1477125) 33554432, degreeTerms% "10818 1;10819 -1;28225 -1;28880 -1;32812 -1;33053 -1;29478 -1;30197 -1;34010 -1;34343 -1;37148 -1;37459 -1;39378 -1;39743 -1;37672 -1;37781 -1;40131 -1;40298 -1;40935 -1;41102 -1;41313 -1;41436 -1;41315 -1;41439 -1;42004 -1;42047 -1;42242 -1;42302 -1;42596 -1;42716 -1;42598 -1;42718 -1;42806 -1;42853 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10819 B12672.80;28225 B12672.143;28880 B12672.97;32812 B12672.121;33053 B12672.98;29478 B12672.133;30197 B12672.99;34010 B12672.122;34343 B12672.100;37148 B12672.139;37459 B12672.155;39378 B12672.123;39743 B12672.102;37672 B12672.134;37781 B12672.103;40131 B12672.124;40298 B12672.104;40935 B12672.142;41102 B12672.105;41313 B12672.125;41436 B12672.147;41315 B12672.135;41439 B12672.156;42004 B12672.126;42047 B12672.157;42242 B12672.140;42302 B12672.109;42596 B12672.127;42716 B12672.110;42598 B12672.136;42718 B12672.111;42806 B12672.128;42853 B12672.112"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10825 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-559773) 67108864, degreeTerms% "10825 1;10831 -1;18808 -1;20625 -1;20632 -1;21368 -1;27382 -1;29615 -1;29624 -1;32009 -1;28853 -1;30170 -1;33037 -1;34325 -1;37461 -1;37782 -1;39746 -1;40299 -1;28891 -1;33056 -1;30200 -1;34346 -1;37471 -1;39756 -1;37789 -1;40307 -1;41090 -1;41425 -1;41431 -1;42041 -1;42303 -1;42719 -1;42730 -1;42854 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10831 B12672.80;18808 B12672.81;20625 B12672.82;20632 B12672.83;21368 B12672.84;27382 B12672.145;29615 B12672.86;29624 B12672.87;32009 B12672.88;28853 B12672.89;30170 B12672.90;33037 B12672.91;34325 B12672.92;37461 B12672.146;37782 B12672.94;39746 B12672.95;40299 B12672.96;28891 B12672.97;33056 B12672.98;30200 B12672.99;34346 B12672.100;37471 B12672.101;39756 B12672.102;37789 B12672.103;40307 B12672.104;41090 B12672.105;41425 B12672.106;41431 B12672.107;42041 B12672.108;42303 B12672.109;42719 B12672.110;42730 B12672.111;42854 B12672.112"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10825 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-147249) 16777216, degreeTerms% "10825 1;10830 -1;19716 -1;20625 -1;21270 -1;21368 -1;29066 -1;29615 -1;31867 -1;32009 -1;29463 -1;30170 -1;33995 -1;34325 -1;37675 -1;37782 -1;40134 -1;40299 -1;32816 -1;33056 -1;34013 -1;34346 -1;39391 -1;39756 -1;40145 -1;40307 -1;41289 -1;41425 -1;41989 -1;42041 -1;42599 -1;42719 -1;42807 -1;42854 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10830 B12672.80;19716 B12672.113;20625 B12672.82;21270 B12672.114;21368 B12672.84;29066 B12672.115;29615 B12672.86;31867 B12672.116;32009 B12672.88;29463 B12672.117;30170 B12672.90;33995 B12672.118;34325 B12672.92;37675 B12672.119;37782 B12672.94;40134 B12672.120;40299 B12672.96;32816 B12672.121;33056 B12672.98;34013 B12672.122;34346 B12672.100;39391 B12672.123;39756 B12672.102;40145 B12672.124;40307 B12672.104;41289 B12672.125;41425 B12672.106;41989 B12672.126;42041 B12672.108;42599 B12672.127;42719 B12672.110;42807 B12672.128;42854 B12672.112"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10825 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-286873) 33554432, degreeTerms% "10825 1;10829 -1;19720 -1;20632 -1;21270 -1;21368 -1;29073 -1;29624 -1;31867 -1;32009 -1;32797 -1;33037 -1;33995 -1;34325 -1;39381 -1;39746 -1;40134 -1;40299 -1;29481 -1;30200 -1;34013 -1;34346 -1;37683 -1;37789 -1;40145 -1;40307 -1;41300 -1;41431 -1;41989 -1;42041 -1;42610 -1;42730 -1;42807 -1;42854 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10829 B12672.80;19720 B12672.129;20632 B12672.83;21270 B12672.114;21368 B12672.84;29073 B12672.130;29624 B12672.87;31867 B12672.116;32009 B12672.88;32797 B12672.131;33037 B12672.91;33995 B12672.118;34325 B12672.92;39381 B12672.132;39746 B12672.95;40134 B12672.120;40299 B12672.96;29481 B12672.133;30200 B12672.99;34013 B12672.122;34346 B12672.100;37683 B12672.134;37789 B12672.103;40145 B12672.124;40307 B12672.104;41300 B12672.135;41431 B12672.107;41989 B12672.126;42041 B12672.108;42610 B12672.136;42730 B12672.111;42807 B12672.128;42854 B12672.112"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10825 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-540429) 67108864, degreeTerms% "10825 1;10828 -1;26488 -1;27382 -1;29066 -1;29615 -1;29073 -1;29624 -1;31867 -1;32009 -1;37150 -1;37461 -1;37675 -1;37782 -1;39381 -1;39746 -1;40134 -1;40299 -1;37169 -1;37471 -1;39391 -1;39756 -1;37683 -1;37789 -1;40145 -1;40307 -1;42243 -1;42303 -1;42599 -1;42719 -1;42610 -1;42730 -1;42807 -1;42854 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10828 B12672.80;26488 B12672.137;27382 B12672.145;29066 B12672.115;29615 B12672.86;29073 B12672.130;29624 B12672.87;31867 B12672.116;32009 B12672.88;37150 B12672.138;37461 B12672.146;37675 B12672.119;37782 B12672.94;39381 B12672.132;39746 B12672.95;40134 B12672.120;40299 B12672.96;37169 B12672.139;37471 B12672.101;39391 B12672.123;39756 B12672.102;37683 B12672.134;37789 B12672.103;40145 B12672.124;40307 B12672.104;42243 B12672.140;42303 B12672.109;42599 B12672.127;42719 B12672.110;42610 B12672.136;42730 B12672.111;42807 B12672.128;42854 B12672.112"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10825 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-295545) 33554432, degreeTerms% "10825 1;10827 -1;28201 -1;28853 -1;29463 -1;30170 -1;32797 -1;33037 -1;33995 -1;34325 -1;37150 -1;37461 -1;37675 -1;37782 -1;39381 -1;39746 -1;40134 -1;40299 -1;40923 -1;41090 -1;41289 -1;41425 -1;41300 -1;41431 -1;41989 -1;42041 -1;42243 -1;42303 -1;42599 -1;42719 -1;42610 -1;42730 -1;42807 -1;42854 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10827 B12672.80;28201 B12672.141;28853 B12672.89;29463 B12672.117;30170 B12672.90;32797 B12672.131;33037 B12672.91;33995 B12672.118;34325 B12672.92;37150 B12672.138;37461 B12672.146;37675 B12672.119;37782 B12672.94;39381 B12672.132;39746 B12672.95;40134 B12672.120;40299 B12672.96;40923 B12672.142;41090 B12672.105;41289 B12672.125;41425 B12672.106;41300 B12672.135;41431 B12672.107;41989 B12672.126;42041 B12672.108;42243 B12672.140;42303 B12672.109;42599 B12672.127;42719 B12672.110;42610 B12672.136;42730 B12672.111;42807 B12672.128;42854 B12672.112"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10825 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-239711) 33554432, degreeTerms% "10825 1;10826 -1;28228 -1;28891 -1;32816 -1;33056 -1;29481 -1;30200 -1;34013 -1;34346 -1;37169 -1;37471 -1;39391 -1;39756 -1;37683 -1;37789 -1;40145 -1;40307 -1;40923 -1;41090 -1;41289 -1;41425 -1;41300 -1;41431 -1;41989 -1;42041 -1;42243 -1;42303 -1;42599 -1;42719 -1;42610 -1;42730 -1;42807 -1;42854 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10826 B12672.80;28228 B12672.143;28891 B12672.97;32816 B12672.121;33056 B12672.98;29481 B12672.133;30200 B12672.99;34013 B12672.122;34346 B12672.100;37169 B12672.139;37471 B12672.101;39391 B12672.123;39756 B12672.102;37683 B12672.134;37789 B12672.103;40145 B12672.124;40307 B12672.104;40923 B12672.142;41090 B12672.105;41289 B12672.125;41425 B12672.106;41300 B12672.135;41431 B12672.107;41989 B12672.126;42041 B12672.108;42243 B12672.140;42303 B12672.109;42599 B12672.127;42719 B12672.110;42610 B12672.136;42730 B12672.111;42807 B12672.128;42854 B12672.112"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10832 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-782997) 67108864, degreeTerms% "10832 1;10836 -1;18809 -1;20626 -2;21369 -1;27383 -1;29616 -2;32010 -1;28857 -2;30173 -2;33040 -2;34327 -2;37463 -2;37783 -2;39747 -2;40300 -2;41091 -1;41426 -2;42042 -1;42304 -1;42720 -2;42855 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10836 B12672.144;18809 B12672.81;20626 B12672.82;20626 B12672.83;21369 B12672.84;27383 B12672.154;29616 B12672.86;29616 B12672.87;32010 B12672.88;28857 B12672.89;30173 B12672.90;33040 B12672.91;34327 B12672.92;37463 B12672.146;37783 B12672.94;39747 B12672.95;40300 B12672.96;28857 B12672.97;33040 B12672.98;30173 B12672.99;34327 B12672.100;37463 B12672.155;39747 B12672.102;37783 B12672.103;40300 B12672.104;41091 B12672.105;41426 B12672.106;41426 B12672.107;42042 B12672.108;42304 B12672.109;42720 B12672.110;42720 B12672.111;42855 B12672.112"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10832 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-237193) 33554432, degreeTerms% "10832 1;10835 -1;19717 -1;20626 -1;21271 -1;21369 -1;29067 -1;29616 -1;31868 -1;32010 -1;29466 -1;30173 -1;33997 -2;34327 -2;37676 -1;37783 -1;40135 -2;40300 -2;32799 -1;33040 -1;39382 -1;39747 -1;41290 -1;41426 -1;41990 -1;42042 -1;42600 -1;42720 -1;42808 -1;42855 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10835 B12672.144;19717 B12672.113;20626 B12672.82;21271 B12672.114;21369 B12672.84;29067 B12672.115;29616 B12672.86;31868 B12672.116;32010 B12672.88;29466 B12672.117;30173 B12672.90;33997 B12672.118;34327 B12672.92;37676 B12672.119;37783 B12672.94;40135 B12672.120;40300 B12672.96;32799 B12672.121;33040 B12672.98;33997 B12672.122;34327 B12672.100;39382 B12672.123;39747 B12672.102;40135 B12672.124;40300 B12672.104;41290 B12672.125;41426 B12672.106;41990 B12672.126;42042 B12672.108;42600 B12672.127;42720 B12672.110;42808 B12672.128;42855 B12672.112"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10832 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-237193) 33554432, degreeTerms% "10832 1;10835 -1;19717 -1;20626 -1;21271 -1;21369 -1;29067 -1;29616 -1;31868 -1;32010 -1;32799 -1;33040 -1;33997 -2;34327 -2;39382 -1;39747 -1;40135 -2;40300 -2;29466 -1;30173 -1;37676 -1;37783 -1;41290 -1;41426 -1;41990 -1;42042 -1;42600 -1;42720 -1;42808 -1;42855 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10835 B12672.144;19717 B12672.113;20626 B12672.82;21271 B12672.114;21369 B12672.84;29067 B12672.115;29616 B12672.86;31868 B12672.116;32010 B12672.88;29466 B12672.117;30173 B12672.90;33997 B12672.118;34327 B12672.92;37676 B12672.119;37783 B12672.94;40135 B12672.120;40300 B12672.96;32799 B12672.121;33040 B12672.98;33997 B12672.122;34327 B12672.100;39382 B12672.123;39747 B12672.102;40135 B12672.124;40300 B12672.104;41290 B12672.125;41426 B12672.106;41990 B12672.126;42042 B12672.108;42600 B12672.127;42720 B12672.110;42808 B12672.128;42855 B12672.112"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10832 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-911087) 33554432, degreeTerms% "10832 1;10834 -1;26489 -1;27383 -1;29067 -2;29616 -2;31868 -1;32010 -1;37152 -2;37463 -2;37676 -2;37783 -2;39382 -2;39747 -2;40135 -2;40300 -2;42244 -1;42304 -1;42600 -2;42720 -2;42808 -1;42855 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10834 B12672.144;26489 B12672.137;27383 B12672.154;29067 B12672.115;29616 B12672.86;29067 B12672.130;29616 B12672.87;31868 B12672.116;32010 B12672.88;37152 B12672.138;37463 B12672.146;37676 B12672.119;37783 B12672.94;39382 B12672.132;39747 B12672.95;40135 B12672.120;40300 B12672.96;37152 B12672.139;37463 B12672.155;39382 B12672.123;39747 B12672.102;37676 B12672.134;37783 B12672.103;40135 B12672.124;40300 B12672.104;42244 B12672.140;42304 B12672.109;42600 B12672.127;42720 B12672.110;42600 B12672.136;42720 B12672.111;42808 B12672.128;42855 B12672.112"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10832 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-452987) 67108864, degreeTerms% "10832 1;10833 -1;28204 -1;28857 -1;29466 -1;30173 -1;32799 -1;33040 -1;33997 -1;34327 -1;37152 -1;37463 -1;37676 -1;37783 -1;39382 -1;39747 -1;40135 -1;40300 -1;40924 -1;41091 -1;41290 -2;41426 -2;41990 -1;42042 -1;42244 -1;42304 -1;42600 -2;42720 -2;42808 -1;42855 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10833 B12672.144;28204 B12672.141;28857 B12672.89;29466 B12672.117;30173 B12672.90;32799 B12672.131;33040 B12672.91;33997 B12672.118;34327 B12672.92;37152 B12672.138;37463 B12672.146;37676 B12672.119;37783 B12672.94;39382 B12672.132;39747 B12672.95;40135 B12672.120;40300 B12672.96;40924 B12672.142;41091 B12672.105;41290 B12672.125;41426 B12672.106;41290 B12672.135;41426 B12672.107;41990 B12672.126;42042 B12672.108;42244 B12672.140;42304 B12672.109;42600 B12672.127;42720 B12672.110;42600 B12672.136;42720 B12672.111;42808 B12672.128;42855 B12672.112"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10832 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-452987) 67108864, degreeTerms% "10832 1;10833 -1;28204 -1;28857 -1;32799 -1;33040 -1;29466 -1;30173 -1;33997 -1;34327 -1;37152 -1;37463 -1;39382 -1;39747 -1;37676 -1;37783 -1;40135 -1;40300 -1;40924 -1;41091 -1;41290 -2;41426 -2;41990 -1;42042 -1;42244 -1;42304 -1;42600 -2;42720 -2;42808 -1;42855 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10833 B12672.144;28204 B12672.141;28857 B12672.89;29466 B12672.117;30173 B12672.90;32799 B12672.131;33040 B12672.91;33997 B12672.118;34327 B12672.92;37152 B12672.138;37463 B12672.146;37676 B12672.119;37783 B12672.94;39382 B12672.132;39747 B12672.95;40135 B12672.120;40300 B12672.96;40924 B12672.142;41091 B12672.105;41290 B12672.125;41426 B12672.106;41290 B12672.135;41426 B12672.107;41990 B12672.126;42042 B12672.108;42244 B12672.140;42304 B12672.109;42600 B12672.127;42720 B12672.110;42600 B12672.136;42720 B12672.111;42808 B12672.128;42855 B12672.112"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1919, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10837 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1304915) 67108864, degreeTerms% "10837 1;10843 -1;18811 -1;20627 -1;20634 -1;21370 -1;27385 -1;29617 -1;29625 -1;32011 -1;28858 -1;30174 -1;33041 -1;34328 -1;37465 -1;37784 -1;39748 -1;40301 -1;28892 -1;33057 -1;30201 -1;34347 -1;37472 -1;39757 -1;37790 -1;40308 -1;41093 -1;41427 -1;41433 -1;42043 -1;42308 -1;42725 -1;42735 -1;42858 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10843 B12672.80;18811 B12672.81;20627 B12672.82;20634 B12672.83;21370 B12672.84;27385 B12672.145;29617 B12672.86;29625 B12672.87;32011 B12672.88;28858 B12672.89;30174 B12672.90;33041 B12672.91;34328 B12672.92;37465 B12672.146;37784 B12672.94;39748 B12672.95;40301 B12672.96;28892 B12672.97;33057 B12672.98;30201 B12672.99;34347 B12672.100;37472 B12672.101;39757 B12672.102;37790 B12672.103;40308 B12672.104;41093 B12672.105;41427 B12672.106;41433 B12672.107;42043 B12672.108;42308 B12672.109;42725 B12672.110;42735 B12672.111;42858 B12672.112"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12848
end
