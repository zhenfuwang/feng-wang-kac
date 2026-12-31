import FengWangKac.BoltzmannCapMassDamping

/-! # Waiting time for decay to a prescribed level -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace CapMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
open LocalMass.Interior
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}

open scoped NNReal

theorem wait_bound {Y : ℝ → ℝ} {k₀ : ℝ≥0} (hst : s ≤ t)
    (hv : LipschitzOnWith k₀ Y (Icc s t)) (hu : ∀ a ∈ Icc s t, |Y a| ≤ 1)
    (hd : 0 ≤ d) (hZ : 0 ≤ Z)
    (he : ∀ᵐ a ∂volume.restrict (Ioc s t), Z ≤ Y a → deriv Y a + d*Y a ≤ 0)
    (hi : exp (-(d*(t-s)))*Y s ≤ Z) :
    Y t ≤ Z := by
  have decayOn (a : ℝ) (ha : a ∈ Icc s t) (hh : ∀ z ∈ Ioc a t, Z ≤ Y z) :
      Y t ≤ exp (-(d*(t-a)))*Y a := by
    have ht : Icc a t ⊆ Icc s t := Icc_subset_Icc ha.1 le_rfl
    have hz : Ioc a t ⊆ Ioc s t := Ioc_subset_Ioc ha.1 le_rfl
    have hb : ∀ᵐ z ∂volume.restrict (Ioc a t), deriv Y z + d*Y z ≤ d*0+0 := by
      filter_upwards [ae_mono (Measure.restrict_mono hz le_rfl) he,
        ae_restrict_mem measurableSet_Ioc] with z h h'
      simpa using h (hh z h')
    have hl := damped_bound ha.2 (hv.mono ht) (fun z h => hu z (ht h)) hd
      (le_refl 0) (R₁ := fun _ => 0) (integrable_zero _ _ _) (ae_of_all _ fun _ => le_rfl) hb
    simpa using hl
  let E := {a ∈ Icc s t | Y a ≤ Z}
  by_cases h : E.Nonempty
  · have hc : IsCompact E := isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.isClosed_le hv.continuousOn continuousOn_const) (fun _ h => h.1)
    obtain ⟨a,h₁,h₂⟩ := hc.exists_isMaxOn h (continuous_id.continuousOn)
    have hh : ∀ z ∈ Ioc a t, Z ≤ Y z := by
      intro z hz
      exact le_of_not_gt fun ht => hz.1.not_ge (h₂
        (show z ∈ E from ⟨⟨h₁.1.1.trans hz.1.le,hz.2⟩,ht.le⟩))
    exact (decayOn a h₁.1 hh).trans ((mul_le_mul_of_nonneg_left h₁.2 (exp_pos _).le).trans
      (mul_le_of_le_one_left hZ (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg hd (sub_nonneg.mpr h₁.1.2))))))
  exact (decayOn s ⟨le_rfl,hst⟩ fun z hz => le_of_not_gt
    fun h' => h ⟨z,⟨hz.1.le,hz.2⟩,h'.le⟩).trans hi

end CapMass
end FengWangKac.Boltzmann.Continuation.Viscosity
