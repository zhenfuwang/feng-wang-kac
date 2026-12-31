import FengWangKac.BoltzmannHSEafCharge

/-! # Uniform budgets above and below the angular switch -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

def brief (b : Angular) (e : Direction) (s : ℝ) (σ : Direction) :=
  if bend e σ ≤ s then b (dot e σ) else 0

def wide (b : Angular) (e : Direction) (s : ℝ) (σ : Direction) :=
  if s < bend e σ then b (dot e σ) else 0

theorem brief_nn (b : Angular) (e : Direction) (s : ℝ) (σ : Direction) :
    0 ≤ brief b e s σ := by unfold brief; split; exact b.nonneg _; exact le_rfl

theorem wide_nn (b : Angular) (e : Direction) (s : ℝ) (σ : Direction) :
    0 ≤ wide b e s σ := by unfold wide; split; exact b.nonneg _; exact le_rfl

theorem brief_le (b : Angular) (e : Direction) (s : ℝ) (σ : Direction) :
    brief b e s σ ≤ b (dot e σ) := by unfold brief; split; exact le_rfl; exact b.nonneg _

theorem wide_le (b : Angular) (e : Direction) (s : ℝ) (σ : Direction) :
    wide b e s σ ≤ b (dot e σ) := by unfold wide; split; exact le_rfl; exact b.nonneg _

theorem split_angle (b : Angular) (e : Direction) (s : ℝ) (σ : Direction) :
    b (dot e σ) = brief b e s σ + wide b e s σ := by
  unfold brief wide
  split_ifs <;> linarith

theorem brief_of_ne (hh : brief b e s σ ≠ 0) : bend e σ ≤ s ∧ b (dot e σ) ≠ 0 := by
  unfold brief at hh
  split at hh
  · exact ⟨by assumption,hh⟩
  contradiction

theorem wide_of_ne (hh : wide b e s σ ≠ 0) : s < bend e σ ∧ b (dot e σ) ≠ 0 := by
  unfold wide at hh
  split at hh
  · exact ⟨by assumption,hh⟩
  contradiction

@[fun_prop] theorem brief_meas (b : Angular) (e : Direction) (s : ℝ) :
    Measurable (brief b e s) := Measurable.ite (measurableSet_le (bend_meas _) measurable_const)
      (b.measurable.comp (measurable_dot _)) measurable_const

@[fun_prop] theorem wide_meas (b : Angular) (e : Direction) (s : ℝ) :
    Measurable (wide b e s) := Measurable.ite (measurableSet_lt measurable_const (bend_meas _))
      (b.measurable.comp (measurable_dot _)) measurable_const

theorem Charges.short (hb : Charges b ν₀ G) (e : Direction) (hs : 0 < s) :
    Expected surface (fun σ => brief b e s σ * bend e σ) (G*s^(1-ν₀)) := by
  refine (hb.minimum e s hs).mono ((brief_meas b e s).mul (bend_meas e))
    (fun σ => mul_nonneg (brief_nn _ _ _ _) (bend_nn _ _)) ?_
  intro σ
  by_cases h : bend e σ ≤ s
  · rw [brief,if_pos h,min_eq_left h]
  rw [brief,if_neg h,zero_mul]
  exact mul_nonneg (b.nonneg _) (le_min (bend_nn _ _) hs.le)

theorem Charges.long (hb : Charges b ν₀ G) (e : Direction) (hs : 0 < s) :
    Expected surface (wide b e s) (G*s^(-ν₀)) := by
  refine (((hb.minimum e s hs).scale (inv_nonneg.mpr hs.le)).trans ?_).mono
    (wide_meas _ _ _) (wide_nn b e s) ?_
  · rw [sub_eq_add_neg,Real.rpow_add hs,Real.rpow_one]
    exact le_of_eq (by field_simp)
  intro σ
  by_cases h : s < bend e σ
  · rw [wide,if_pos h,min_eq_right h.le]
    exact le_of_eq (by field_simp)
  rw [wide,if_neg h]
  exact mul_nonneg (inv_nonneg.mpr hs.le) (mul_nonneg (b.nonneg _) (le_min (bend_nn _ _) hs.le))

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
