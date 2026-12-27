import FengWangKac.BoltzmannAngularPowers
import FengWangKac.BoltzmannDeflectionCut

/-! # Grazing gain for separated high-energy particles -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums

def SmallChanges (W : Rate) : Prop := ∀ z, W z ≠ 0 → deflection z ≤ 1

theorem SmallChanges.mono (h : SmallChanges W) (hw : ∀ z, W' z ≤ W z) :
    SmallChanges W' := fun z hz => h z
      (((W'.nonneg z).lt_of_ne hz.symm).trans_le (hw z)).ne'

theorem smallDeflection_support (W : Rate) : SmallChanges ((smallDeflection 1).keep W) :=
  fun _ h => (smallDeflection 1).support h

theorem angle_defect (s : ℝ) : 1-cos s ≤ s^2 := by
  have hc := cos_two_mul (s/2)
  rw [mul_div_cancel₀ _ two_ne_zero] at hc
  have hh := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs : |sin (s/2)| ≤ |s/2|) 2
  rw [sq_abs,sq_abs] at hh
  linarith [sq_nonneg s,Real.sin_sq_add_cos_sq (s/2)]

theorem angle_defect_scaled (hm : 0 < m) (hδ : 0 ≤ δ) (ht : 0 ≤ t) (hb : m*t^2 ≤ 64) :
    m^δ * (1-cos t) ≤ 64^δ * t^(2-2*δ) := by
  rcases ht.eq_or_lt with he|hp
  · rw [← he,cos_zero,sub_self,mul_zero]
    positivity
  refine (mul_le_mul_of_nonneg_left (angle_defect t) (Real.rpow_nonneg hm.le δ)).trans ?_
  refine le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hb hδ)
      (Real.rpow_nonneg ht (2-2*δ)))
  rw [Real.mul_rpow hm.le (sq_nonneg _),mul_assoc,← Real.rpow_two,← Real.rpow_mul ht,
    ← Real.rpow_add hp,add_sub_cancel]

def separatedCost (b : Angular) (γ δ : ℝ) :=
  (1/8:ℝ)^(γ+2) * 64^δ * angleMoment b (2-2*δ)

theorem separatedCost_nonneg (b : Angular) (γ δ : ℝ) : 0 ≤ separatedCost b γ δ :=
  mul_nonneg (by positivity) (angleMoment_nonneg _ _)

theorem scaled_defect (hγ : γ ≤ -2) (hδ : 0 ≤ δ) (hm : 1 ≤ m) (hr : 0 ≤ r)
    (hp : m ≤ 64*r^2) (ht : 0 ≤ t) (hi : r*t ≤ 1) (hx : x₁ ≤ r^γ*y₁)
    (hy : 0 ≤ y₁) :
    m^δ * (x₁*(r^2*(1-cos t))) ≤ ((1/8:ℝ)^(γ+2)*64^δ) * (y₁*t^(2-2*δ)) := by
  have h₁ : 1/8 ≤ r := by
    apply le_of_sq_le_sq _ hr
    linarith only [hm,hp]
  have hr' : 0 < r := by linarith only [h₁]
  have hu : m*t^2 ≤ 64 := by
    have ha := pow_le_pow_left₀ (mul_nonneg hr ht) hi 2
    rw [mul_pow,one_pow] at ha
    linarith only [ha,mul_le_mul_of_nonneg_right hp (sq_nonneg t)]
  have hd := angle_defect_scaled (one_pos.trans_le hm) hδ ht hu
  have hn := sub_nonneg.mpr (cos_le_one t)
  have hm' := one_pos.trans_le hm
  calc
    _ ≤ m^δ * (r^γ*y₁ * (r^2*(1-cos t))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx (by positivity)) (by positivity)
    _ = r^(γ+2) * (m^δ*(1-cos t)) * y₁ := by
      rw [Real.rpow_add hr',Real.rpow_two]
      ring
    _ ≤ (1/8:ℝ)^(γ+2) * (64^δ*t^(2-2*δ)) * y₁ := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul
        (Real.rpow_le_rpow_of_exponent_nonpos (by norm_num) h₁
          (by linarith only [hγ] : γ+2 ≤ 0)) hd (by positivity) (by positivity)) hy
    _ = _ := by ring

theorem SmallChanges.scaled_bound (hw : ∀ z, W z ≤ full b γ z) (h : SmallChanges W)
    (hγ : γ ≤ -2) (hδ : 0 ≤ δ) (hm : 1 ≤ m) (hp : m ≤ 64*speed p^2) (σ : Direction) :
    m^δ * (W (p,σ)*(speed p^2*(1-dot (incoming p) σ))) ≤
      ((1/8:ℝ)^(γ+2)*64^δ) * powerWeight b (2-2*δ) (dot (incoming p) σ) := by
  by_cases hz : W (p,σ) = 0
  · simp only [hz,zero_mul,mul_zero]
    exact mul_nonneg (by positivity) (powerWeight_nonneg _ _ _)
  have hd : speed p * arccos (dot (incoming p) σ) ≤ 1 := h (p,σ) hz
  have hh := scaled_defect hγ hδ hm (speed_nonneg p) hp
    (arccos_nonneg (dot (incoming p) σ)) hd
    ((hw (p,σ)).trans (full_dom b γ p σ)) (b.nonneg (dot (incoming p) σ))
  have ha := abs_le.mp (abs_dot (incoming p) σ)
  rw [Real.cos_arccos ha.1 ha.2] at hh
  unfold powerWeight
  exact hh

end FengWangKac.Boltzmann
