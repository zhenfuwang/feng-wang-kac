import FengWangKac.RotationModes

/-! # Finite angular expansions in even degree -/

noncomputable section
open scoped ContDiff
open Finset

namespace FengWangKac.Rotation.Solid

def Resolved (B : ℝ) (p : Velocity → ℝ) : Prop :=
  ∃ (s : Finset ℝ) (q : ℝ → Velocity → ℝ),
    (∀ a ∈ s, a ≤ B ∧ (a = 0 ∨ 6 ≤ a) ∧ Mode a (q a)) ∧
    ∀ x, p x = ∑ a ∈ s, q a x

theorem Hom.resolved (m : ℕ) {p : Velocity → ℝ} (hp : Hom (2*m) p) :
    Resolved (level (2*m)) p := by
  classical
  induction m generalizing p with
  | zero =>
    obtain ⟨c,rfl⟩ := hp.constant rfl
    refine ⟨{0},fun _ _ => c,?_,by simp⟩
    intro a ha
    obtain rfl := mem_singleton.mp ha
    exact ⟨by simp [level],Or.inl rfl,contDiff_const,fun x => by simp [lap_scalar]⟩
  | succ m ih =>
    obtain ⟨q,hq,he⟩ := hp.second
    rw [show 2*(m+1)-2 = 2*m by omega] at hq
    obtain ⟨s,w,hw,hq'⟩ := ih hq
    let b := level (2*(m+1))
    have hb : ∀ a ∈ s, a < b := fun a ha =>
      (hw a ha).1.trans_lt (level_lt (by omega : 2*m < 2*(m+1)))
    have h₆ : 6 ≤ b := by
      by_cases hm : m = 0
      · norm_num [b,hm,level]
      exact (show (6:ℝ) = level 2 by norm_num [level]).le.trans
        (level_lt (by omega : 2 < 2*(m+1))).le
    simp_rw [hq'] at he
    obtain ⟨r,hr,hg⟩ := cancel_lower hp.smooth he (fun a ha => (hw a ha).2.2) hb
    let g := fun x => p x + (-1) * ∑ a ∈ s, r a x
    let u := fun a => if a = b then g else r a
    have hu (a : ℝ) (ha : a ∈ s) : u a = r a := if_neg (hb a ha).ne
    refine ⟨insert b s,u,?_,?_⟩
    · intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · exact ⟨le_rfl,Or.inr h₆,by simpa only [u,if_true] using hg⟩
      · exact ⟨(hb a ha).le,(hw a ha).2.1,by rw [hu a ha]; exact hr a ha⟩
    · intro x
      have hn : b ∉ s := fun h => (hb b h).false
      rw [sum_insert hn,show u b = g from if_pos rfl,
        sum_congr rfl (show ∀ a ∈ s, u a x = r a x from fun a ha => congrFun (hu a ha) x)]
      unfold g
      ring

theorem Hom.expansion {n : ℕ} {p : Velocity → ℝ} (hp : Hom n p) : EvenExpansion p := by
  rcases Nat.even_or_odd n with h | h
  · obtain ⟨m,hm⟩ := h
    rw [← two_mul] at hm
    subst n
    obtain ⟨s,q,hq,he⟩ := Hom.resolved m hp
    refine ⟨s,q,fun a ha => (hq a ha).2,fun x => ?_⟩
    rw [hp.parity,pow_mul,neg_one_sq,one_pow,one_mul,← he]
    ring
  · refine ⟨∅,fun _ _ => 0,by simp,fun x => ?_⟩
    rw [hp.parity,h.neg_one_pow]
    simp

end FengWangKac.Rotation.Solid
