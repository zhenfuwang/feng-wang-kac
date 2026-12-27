import FengWangKac.BoltzmannSpeedRate

/-! # Production outside a small ball and exact splitting of the inner contribution -/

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

theorem radialFactor_times_speed (hl : -3 ≤ γ) (hr : 0 ≤ r) (hu : r ≤ 1) :
    radialFactor γ r * r ≤ 1 := by
  rcases hr.eq_or_lt with he | hp
  · simp [radialFactor,← he]
  rw [radialFactor_eq γ hp,← rpow_add_one hp.ne']
  exact rpow_le_one hp.le hu (by linarith only [hl])

theorem far_active (W : Rate) (hl : -3 ≤ γ) (hr : 0 < ρ) :
    ActiveBound (W.far ρ) γ ρ⁻¹ := by
  rintro p hp ⟨σ,hσ⟩
  have he : ρ ≤ speed p := by
    by_contra! hh
    exact hσ (by rw [Rate.far_eq,if_neg (not_lt.mpr hh.le)])
  rw [← one_div,le_div_iff₀ hr]
  exact (mul_le_mul_of_nonneg_left he (radialFactor_nonneg _ (speed_nonneg p))).trans
    (radialFactor_times_speed hl (speed_nonneg p) hp)

namespace SoftPart

theorem finite (h : SoftPart b γ W K) (hf : RegularSlice f a m L)
    (hs : Sector S R) (hx : SectorLaw S x) (k : Fin n) :
    FiniteProduction W x f k := by
  obtain ⟨d,M,hd⟩ := hx.band
  have hg := hf.bounds
  have hl := fun v (hv : ‖v‖ ≤ R) =>
    log_bound (hg.floor_pos R) (show f v ∈ Icc _ _ from ⟨hg.local_floor hv,hg.upper_const v⟩)
  exact hs.finite_production h.bounded hf.density hl hd k

theorem partition (h : SoftPart b γ W K) (hf : RegularSlice f a m L)
    (hs : Sector S R) (hx : SectorLaw S x) (k : Fin n) (ρ : ℝ) :
    production W x f k = production (W.near ρ) x f k + production (W.far ρ) x f k := by
  simpa only [one_mul] using (W.speed_partition ρ).production_eq hf.density
    (pairIntegrable_of_bounded (h.near ρ).bounded hf.density.integrable)
    (pairIntegrable_of_bounded (h.far ρ).bounded hf.density.integrable)
    ((h.near ρ).finite hf hs hx k) ((h.far ρ).finite hf hs hx k)

theorem outer (h : SoftPart b γ W K) (hf : RegularSlice f a m L) (hr : 0 < ρ)
    (hn : 2 ≤ n) (hs : Sector S R) (hx : SectorLaw S x) (k : Fin n) :
    production (W.far ρ) x f k ≤ softLinearConstant a m L b.betaTwo ρ⁻¹ *
      (normalizedEntropy x (tensorDensity f)+(n:ℝ)⁻¹) :=
  (far_active W h.lower hr).production h.folded h.lower h.upper (inv_nonneg.mpr hr.le)
    hf (h.far ρ).dominated (h.far ρ).axial (h.far ρ).bounded hn hs hx k

end SoftPart

end FengWangKac.Boltzmann
