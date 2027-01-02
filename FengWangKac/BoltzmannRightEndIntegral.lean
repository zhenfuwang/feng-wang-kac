import FengWangKac.BoltzmannRightEndLower

/-! # From a time majorant on the right angular cone to disjoint interval payments -/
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

def Covers (u : ℝ → Velocity → ℝ) (s κ ν d : ℝ) (n : ℕ) (Z : ℝ → ℝ) :=
  ∀ᵐ t ∂volume.restrict (Ioc s (s+d)), ∀ i < n,
    t ≤ s+d*MassTime.radius i^ν →
      CapMass.peak (u t) (MassTime.radius i) ≤ Z t * MassTime.radius i^(κ+ν)

def primitive (s : ℝ) (Z : ℝ → ℝ) (a : ℝ) := ∫ t in Ioc s (s+a), Z t

theorem primitive_sub (hi : IntegrableOn Z₁ (Ioc s (s+d))) (ha : 0 ≤ a) (hab : a ≤ A)
    (hA : A ≤ d) :
    primitive s Z₁ A - primitive s Z₁ a = ∫ t in Ioc (s+a) (s+A), Z₁ t := by
  have h₁ := le_add_of_nonneg_right (a := s) ha
  have h₂ := add_le_add_left hab s
  have h₃ : s+A ≤ s+d := by linarith only [hA]
  have hi' := hi.mono_set (Ioc_subset_Ioc_right h₃)
  have h := intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le h₁).mpr (hi'.mono_set (Ioc_subset_Ioc_right h₂)))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le h₂).mpr (hi'.mono_set (Ioc_subset_Ioc_left h₁)))
  rw [intervalIntegral.integral_of_le h₁,intervalIntegral.integral_of_le h₂,
    intervalIntegral.integral_of_le (h₁.trans h₂)] at h
  exact sub_eq_iff_eq_add.mpr ((add_comm _ _).trans h).symm

theorem Covers.payments (hw : Covers u s κ ν d n Z₁)
    (hν : 0 < ν) (hd : 0 < d) (hz : ∀ t, 0 ≤ Z₁ t)
    (hi : IntegrableOn Z₁ (Ioc s (s+d))) :
    Payments u s κ ν d n (primitive s Z₁) := by
  constructor
  · intro a ha b hb hab
    rw [← sub_nonneg,primitive_sub hi ha.1 hab hb.2]
    exact integral_nonneg hz
  intro i hn a ha L _ h
  have hr := ratio_mem hν
  have hp := radius_pos i
  have h₀ := ha.2.trans (mul_le_of_le_one_right hd.le
    (Real.rpow_le_one hp.le (radius_one i) hν.le))
  have h₁ := mul_nonneg hr.1.le ha.1.le
  have h₂ := mul_le_of_le_one_left ha.1.le hr.2.le
  have h₃ : s+ratio ν*a ≤ s+a := by linarith only [h₂]
  have hsub : Ioc (s+ratio ν*a) (s+a) ⊆ Ioc s (s+d) :=
    Ioc_subset_Ioc (le_add_of_nonneg_right h₁) (by linarith only [h₀])
  have hi' := hi.mono_set hsub
  have hh : (∫ t in Ioc (s+ratio ν*a) (s+a), L) ≤
      ∫ t in Ioc (s+ratio ν*a) (s+a), Z₁ t * MassTime.radius i^(κ+ν) := by
    refine integral_mono_ae (integrableOn_const measure_Ioc_lt_top.ne)
      (hi'.mul_const _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_mono (Measure.restrict_mono hsub le_rfl) hw] with t ht ht'
    exact (h _ ht).trans (ht' i hn (ht.2.trans (by linarith only [ha.2])))
  rw [setIntegral_const,Real.volume_real_Ioc_of_le h₃,smul_eq_mul,integral_mul_const] at hh
  rw [primitive_sub hi h₁ h₂ h₀]
  linarith only [hh]

end RightEnd
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
