import FengWangKac.BoltzmannApproxCapsMixture
import FengWangKac.BoltzmannHSUafVelocity

/-! # Differentiating cap observables on the regularized flow -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace ApproximationCaps
open CapMass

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
variable {b₁ b' : Angular} {β₁ : ℝ → ℝ} {ν₁ l₁ D₁ c₁ C₁ G₁ N₁ j₁ θ₁ : ℝ}
variable {π₁ : Powers κ ν₀ j} {π₂ : Powers κ ν₁ j}

theorem sampled_derivative (hu : LogSolution b γ u T c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) (ht : t ∈ Ioo 0 T) (hp : Probe r ψ) (x : Velocity) :
    HasDerivAt (fun s => sample ψ (u s) x) (sample ψ (softQ b γ (u t)) x) t := by
  have hf := hu.slice t (Ioo_subset_Icc_self ht)
  have hi := (gaussian_integrable_velocity (half_pos (half_pos hf.bounds.decay))).const_mul
    (fluxConstant L C a b)
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp isOpen_Ioo t ht
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s v => ψ (v-x) * u s v) (F' := fun s v => ψ (v-x) * softQ b γ (u s) v)
    (μ := volume) hε ?_ (hp.int (Density.of_slice hf) x)
    (hp.int_of_integrable (TimeScore.soft_int hf hb hγ) x).aestronglyMeasurable
    ?_ hi ?_).2
  · filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact (hp.int (Density.of_slice (hu.slice s hs)) x).aestronglyMeasurable
  · filter_upwards with v s hs
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      ((Real.norm_eq_abs _).trans_le (hp.bound _))).trans
        (soft_majorant (hu.slice s (Ioo_subset_Icc_self (he hs))) hb hγ v)
  filter_upwards with v s hs
  exact (slice_derivative hu hb hγ v (he hs)).const_mul _

theorem sampled_motion (S : Scheme b γ f) (i : ℕ) (ht : 0 < t) (hr : 0 < r) (x : Velocity) :
    HasDerivAt (fun s => sample (CapMass.cap r) (S.path i s) x)
      (CapMass.motion (S.law i) (exponent γ i) (S.path i t) x r) t := by
  obtain ⟨_,_,_,_,_,hu⟩ := S.regular i (t+1) (by linarith)
  have ht' : t ∈ Ioo (0:ℝ) (t+1) := ⟨ht,by linarith⟩
  have hf := hu.slice _ (Ioo_subset_Icc_self ht')
  have hb := S.first_law i
  have hγ := S.kinetic i
  have hd := (TimeScore.path_control S ht.le hγ i).integrable hb
  have hp := CapMass.probe_cap hr
  have hh := sampled_derivative hu hb.folded hγ ht' hp x
  rw [← CapMass.flux_test (slice_test hf hb hγ hr x) hd hr]
  have hm : Measurable (fun v => CapMass.cap r (v-x)) :=
    hp.cont.measurable.comp (measurable_id.sub measurable_const)
  have hv (v) : ‖CapMass.cap r (v-x)‖ ≤ 1 := (Real.norm_eq_abs _).trans_le (hp.bound _)
  have he : sample (CapMass.cap r) (softQ (S.law i) (exponent γ i) (S.path i t)) x =
      sample (CapMass.cap r) (flux (S.law i) (exponent γ i) (S.path i t)) x := by
    rw [sample,sample,TimeScore.soft_formula hf hb.folded hγ hd hm hv,flux_eq,
      collision_test hd hm hv]
    exact integral_congr_ae (ae_of_all _ fun _ => (mul_left_comm _ _ _).symm)
  rwa [← he]

end ApproximationCaps
end FengWangKac.Boltzmann.Continuation.Viscosity
