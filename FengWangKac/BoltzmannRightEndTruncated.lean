import FengWangKac.BoltzmannRightEndDensity

/-! # Integrating the right cone test with a scale dependent truncation -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ c₀ C₀ η₀ r₀ δ₀ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ Y₀ H₁ H₂ H₃ δ₁ : ℝ}
namespace RightEnd
open LocalMass.Interior CriticalBand Sharp.Rosenthal CapMass Partial
open MassTime (radius_pos radius_one twice)
variable {Z₁ : ℝ → ℝ} {k : ℕ} {A₂ A₃ K₁ α₁ V₀ : ℝ}

def boundAt (n : ℕ) (α : ℝ) := (MassTime.radius n)^(-α)

theorem boundAt_pos (n : ℕ) (α : ℝ) : 0 < boundAt n α :=
  Real.rpow_pos_of_pos (radius_pos n) _

theorem unit_bound (hf : Density f) (ha : 0 ≤ α) (hi : i ≤ n) :
    CapMass.peak f (MassTime.radius i) ≤ boundAt n α*(MassTime.radius i)^α := by
  have hn := radius_pos n
  refine (peak_unit hf (radius_pos i)).trans ?_
  rw [boundAt,Real.rpow_neg hn.le,← div_eq_inv_mul,one_le_div (by positivity)]
  exact Real.rpow_le_rpow hn.le (MassTime.radius_anti hi) ha

def truncate (n : ℕ) (α : ℝ) (Y : ℝ → ℝ) (t : ℝ) := min (Y t) (boundAt n α)

theorem truncate_nn (n : ℕ) (α : ℝ) (hy : ∀ t, 0 ≤ Z₁ t) (t : ℝ) :
    0 ≤ truncate n α Z₁ t := le_min (hy _) (boundAt_pos _ _).le

theorem truncate_int (n : ℕ) (α : ℝ) (hy : ∀ t, 0 ≤ Z₁ t) (hm : Measurable Z₁)
    (s T : ℝ) : IntegrableOn (truncate n α Z₁) (Ioc s T) := by
  refine (integrableOn_const (C := boundAt n α) measure_Ioc_lt_top.ne).mono'
    (hm.min measurable_const).aestronglyMeasurable (ae_of_all _ fun t => ?_)
  change ‖truncate n α Z₁ t‖ ≤ _
  rw [Real.norm_of_nonneg (truncate_nn n α hy t)]
  exact min_le_right _ _

/-- The level is truncated by the inverse of the smallest tested ball
mass. The time majorant may be chosen separately at each cutoff. -/
def Truncated (u : ℝ → Velocity → ℝ) (s κ ν P : ℝ) : Prop :=
  ∃ τ > (0:ℝ), ∀ c > (0:ℝ), ∃ᶠ n : ℕ in atTop,
    ∃ Y : ℝ → ℝ, (∀ t, 0 < Y t) ∧ Measurable Y ∧
      (∀ᵐ t ∂volume.restrict (Ioc s (s+τ)), ∀ i < n,
        t ≤ s+τ*MassTime.radius i^ν →
          Levels (u t) (MassTime.radius i) (κ+ν) P (Y t)) ∧
      (∫ t in Ioc s (s+τ), truncate n (κ+ν) Y t) ≤ c*Real.log (n:ℝ)

theorem Truncated.small (h : Truncated u s κ ν P) (hl : S.Limit φ u)
    (hs : 0 ≤ s) (ha : 0 ≤ κ+ν) (hp : 1 < P) : Small u s κ ν := by
  obtain ⟨τ,hτ,h⟩ := h
  have hf := one_pos.trans_le (factor_one hp)
  refine ⟨τ,hτ,fun c hc => (h (c/factor P) (by positivity)).mono ?_⟩
  rintro n ⟨Y,hy,hm,hw,hi⟩
  have hn := truncate_nn n (κ+ν) (fun t => (hy t).le)
  refine ⟨fun t => factor P*truncate n (κ+ν) Y t,fun t => mul_nonneg hf.le (hn t),
    (truncate_int n (κ+ν) (fun t => (hy t).le) hm _ _).const_mul _,?_,?_⟩
  · filter_upwards [hw,ae_restrict_mem measurableSet_Ioc] with t ht ht'
    intro i h' ht₀
    have hd := hl.density _ (hs.trans ht'.1.le)
    unfold truncate
    rcases le_total (Y t) (boundAt n (κ+ν)) with hY|hY
    · rw [min_eq_left hY]
      exact (ht i h' ht₀).peak hd (radius_pos i) hp (hy t)
    rw [min_eq_right hY]
    exact (unit_bound hd ha h'.le).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (boundAt_pos _ _).le (factor_one hp))
      (Real.rpow_nonneg (radius_pos _).le _))
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hi hf.le).trans_eq ?_
  field_simp

end RightEnd
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
