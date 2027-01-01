import FengWangKac.BoltzmannSpatialStartFlux
import FengWangKac.BoltzmannHSEarDual

/-! # One short-time estimate for all centers and all radii above a given scale -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace SpatialStart
open Fisher Fisher.Temporal Appendix.ClassicalUpgrade Comparison
open Fisher.LocalCap
open Fluctuation TimeScore

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}

variable {X₁ ν₁ Y₁ D₁ : ℝ}

theorem variation (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hν : ν₀ < 1) (ht : 0 ≤ t) (h₀ : VerySoft γ₀) (hle : γ₀ ≤ γ)
    (hK : 1 ≤ K) (hg : ∀ s ∈ Icc (0:ℝ) t, CapMass.Growth (u s) 0 K 2)
    (ha : 0 < a) (hr : a ≤ r) (x : Velocity) :
    sample (CapMass.cap r) (u t) x ≤ sample (CapMass.cap r) f x + cost b K γ₀ a*t := by
  have hp := CapMass.probe_cap (ha.trans_le hr)
  have h : LipschitzOnWith ⟨S.modulus,S.modulus_pos.le⟩
      (fun t => sample (CapMass.cap r) (u t) x) (Icc 0 t) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy s hs
    rw [Real.dist_eq,Real.dist_eq]
    exact (hp.sample_dist (hl.density _ hy.1) (hl.density _ hs.1) x).trans
      (hl.lipschitz hy.1 hs.1)
  let F (s : ℝ) := sample (CapMass.cap r) (u s) x - cost b K γ₀ a*s
  have hd (s : ℝ) (hs : s ∈ interior (Icc (0:ℝ) t)) :
      ∃ d ≤ (0:ℝ), HasDerivAt F d s := by
    rw [interior_Icc] at hs
    have hf := flux_bound hl hb hν hs.1.le h₀ hle hK (hg _ (Ioo_subset_Icc_self hs)) ha hr x
    refine ⟨_,sub_nonpos.mpr hf,?_⟩
    simpa only [mul_one] using (sample_deriv hl hs.1 hp x).sub
      ((hasDerivAt_id' s).const_mul (cost b K γ₀ a))
  have hm : AntitoneOn F (Icc 0 t) := antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
    (h.continuousOn.sub (continuousOn_const.mul continuousOn_id))
    (fun s hs => (hd s hs).choose_spec.2.differentiableAt.differentiableWithinAt)
    (fun s hs => (hd s hs).choose_spec.2.deriv.trans_le (hd s hs).choose_spec.1)
  have hh := hm (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  unfold F at hh
  rw [hl.initial,mul_zero,sub_zero] at hh
  exact sub_le_iff_le_add.mp hh

end SpatialStart
end FengWangKac.Boltzmann.Continuation.Viscosity
