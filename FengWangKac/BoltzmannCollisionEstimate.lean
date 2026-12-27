import FengWangKac.BoltzmannTermRule

/-! # Isolating the principal operator for all ordered derivatives -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Boltzmann

variable {b : Angular} {ε γ ν θ s t r c a L C T R m M : ℝ}
variable {σ τ ω e d : Direction} {v w y z : Velocity} {p : Pair}
variable {f g h : Velocity → ℝ} {β : ℝ → ℝ}

open Sums Higher HigherBernstein Bernstein
open scoped ContDiff

variable {P A B : Velocity → ℝ} {I J K : Word} {i j : Fin 3}
variable {n k : ℕ} {x : Spin} {L₀ K₀ Λ : ℝ}
variable {ρ : Measure ℝ} {δ : ℝ}

def principalTerm (ρ : Measure ℝ) (γ a : ℝ) (h : Velocity → ℝ) (v : Velocity)
    (I J K : Word) :=
  if I = [] ∧ K = [] then transportPart ρ γ (thermal a 0) (partialD J h) h v else 0

def principalMotion (ρ : Measure ℝ) (γ a : ℝ) (h : Velocity → ℝ) (I : Word) (v : Velocity) :=
  transportPart ρ γ (thermal a 0) (partialD I h) h v

def crudeCost (ρ : Measure ℝ) (γ a Λ L : ℝ) := 27 * (2*Λ*L^2 * (ρ.real univ * veilCost a γ))

theorem crudeCost_nonneg (ρ : Measure ℝ) (γ a L : ℝ) (hΛ : 0 ≤ Λ) :
    0 ≤ crudeCost ρ γ a Λ L := by
  have := veilCost_nonneg a γ
  have := measureReal_nonneg (μ := ρ) (s := univ)
  unfold crudeCost
  positivity

theorem regularCollision_crude (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hγ : VerySoft γ)
    (hM : MaxwellBounds a Λ) (hc : Cubic h m L) (hi : I.length ≤ 3) (v : Velocity) :
    |partialD I (regularCollision ρ γ a h) v| ≤ crudeCost ρ γ a Λ L := by
  have hb (I J K : Word) (hw : I.length + J.length + K.length ≤ 3) :
      |collisionTerm ρ γ a h I J K v - 0| ≤ 2*Λ*L^2 * (ρ.real univ * veilCost a γ) := by
    rw [sub_zero]
    exact trilinear_crude hγ (hM I (by omega)) (hc.sup (I := J) (by omega))
      (hc.sup (I := K) (by omega)) _
  have he := collisionTerm_estimate (I := []) (J := []) (K := []) (W := I)
    hγ hM hc (by simpa using hi) v (fun _ _ _ => 0) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl) hb
  rw [sub_zero] at he
  have ht := hM.base.pos
  have := veilCost_nonneg a γ
  have := measureReal_nonneg (μ := ρ) (s := univ)
  exact he.trans (mul_le_mul_of_nonneg_right
    ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hi).trans_eq (by norm_num : (3:ℝ)^3 = 27))
      (by positivity))

theorem PowerAngles.term_estimate (hb : PowerAngles b β ν θ c C) (hε : ε ∈ Ioc (0:ℝ) 1)
    (hδ : 0 < δ) (hγ : VerySoft γ) (hM : MaxwellBounds a Λ) (hc : Cubic h m L)
    (v : Velocity) (I J K : Word) (hw : I.length + J.length + K.length ≤ 3) :
    |collisionTerm (regularAngles b ν θ ε) γ a h I J K v -
      principalTerm (regularAngles b ν θ ε) γ a h v I J K| ≤
      derivativeCost b ν θ c C γ a m Λ L δ +
        δ * cubicDissipation (regularAngles b ν θ ε) γ a m h v := by
  haveI := hb.finite hε.1
  have hr := regularAngles_le hb.exponent.1 hε.1 b θ
  have hl : lowCost a γ Λ (9*L)*b.betaTwo ≤
      derivativeCost b ν θ c C γ a m Λ L δ +
        δ * cubicDissipation (regularAngles b ν θ ε) γ a m h v :=
    le_trans (le_add_of_nonneg_right (mul_nonneg
      (mixedCost_nonneg hb hc.floor_pos hM.base.pos.le L hδ) (veilCost_nonneg a γ)))
      (le_add_of_nonneg_right (mul_nonneg hδ.le
        (cubicDissipation_nonneg hc.floor_pos hM.base.temperature _ _ _ _)))
  rw [principalTerm,collisionTerm]
  split
  · rename_i hh
    obtain ⟨rfl,rfl⟩ := hh
    have hj := hc.sup_nine (I := J) (by simpa using hw)
    have hk : SupBound h (9*L) := hc.sup_nine (I := []) (by simp)
    rw [HigherBernstein.nil,HigherBernstein.nil,trilinear_split hγ hM.base hj hk,
      add_sub_cancel_right]
    exact (trilinear_low hb.folded hr hγ hM.base (constant_test (hj.bound v)) hk v).trans hl
  rename_i hh
  rw [sub_zero]
  by_cases hj : J.length ≤ 1
  · exact (trilinear_low hb.folded hr hγ (hM I (by omega)) (hc.test hj)
      (hc.sup_nine (I := K) (by omega)) v).trans hl
  have hj' : J.length ≤ 2 := by
    by_contra he
    exact hh ⟨List.length_eq_zero_iff.mp (by omega),List.length_eq_zero_iff.mp (by omega)⟩
  exact hb.trilinear_mixed hε hδ hγ hc hj' (hM I (by omega))
    (hc.first_bound (I := K) (by omega)) v

theorem PowerAngles.derivative_estimate (hb : PowerAngles b β ν θ c C) (hε : ε ∈ Ioc (0:ℝ) 1)
    (hδ : 0 < δ) (hγ : VerySoft γ) (hM : MaxwellBounds a Λ) (hc : Cubic h m L)
    (hi : I.length ≤ 3) (v : Velocity) :
    |partialD I (regularCollision (regularAngles b ν θ ε) γ a h) v -
      principalMotion (regularAngles b ν θ ε) γ a h I v| ≤
      27 * (derivativeCost b ν θ c C γ a m Λ L δ +
        δ * cubicDissipation (regularAngles b ν θ ε) γ a m h v) := by
  haveI := hb.finite hε.1
  have he := collisionTerm_estimate (I := []) (J := []) (K := []) (W := I)
    hγ hM hc (by simpa using hi) v (principalTerm (regularAngles b ν θ ε) γ a h v)
    (by intros; simp [principalTerm]) (by intros; simp [principalTerm])
    (hb.term_estimate hε hδ hγ hM hc v)
  rw [List.append_nil,principalTerm,if_pos ⟨rfl,rfl⟩] at he
  exact he.trans (mul_le_mul_of_nonneg_right
    ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hi).trans_eq (by norm_num : (3:ℝ)^3 = 27))
    (add_nonneg (derivativeCost_nonneg hb hc.floor_pos hM.base.pos.le γ a L hδ)
      (mul_nonneg hδ.le (cubicDissipation_nonneg hc.floor_pos hM.base.temperature _ _ _ _))))

end FengWangKac.Boltzmann
