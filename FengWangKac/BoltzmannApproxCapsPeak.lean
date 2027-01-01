import FengWangKac.BoltzmannApproxCapsDerivative
import FengWangKac.BoltzmannCapMassDerivative

/-! # Peak derivatives along every regular approximation -/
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

theorem attained (S : Scheme b γ f) (i : ℕ) (ht : 0 ≤ t) (hr : 0 < r) (hu : r ≤ 1) :
    ∃ x, AtPeak (S.path i t) r x := by
  let W := sample (CapMass.cap r) (S.path i t)
  have hf := S.densities i ht
  by_cases h : ∃ y, 0 < W y
  · obtain ⟨y,hy⟩ := h
    obtain ⟨M,hM,hm⟩ := S.moments 1
    let R := max ‖y‖ (3*M/W y)
    obtain ⟨x,_,hx⟩ := (isCompact_closedBall (0:Velocity) R).exists_isMaxOn
      (show (closedBall (0:Velocity) R).Nonempty from
        ⟨y,mem_closedBall.mpr (by rw [dist_zero_right]; exact le_max_left _ _)⟩)
      ((CapMass.probe_cap hr).sample_cont hf).continuousOn
    refine ⟨x,fun z => ?_⟩
    by_cases hz : ‖z‖ ≤ R
    · exact hx (mem_closedBall.mpr (by rwa [dist_zero_right]))
    have hy' := hx (show y ∈ closedBall (0:Velocity) R from
      mem_closedBall.mpr (by rw [dist_zero_right]; exact le_max_left _ _))
    refine le_trans ?_ hy'
    obtain ⟨_,_,_,_,_,hs⟩ := S.slice i ht
    have h₁ := position_cost hf hr hu (n := 1) (M := M)
      ⟨Relaxation.weight_int hs (by decide),hm i t ht⟩ z
    rw [pow_one,pow_one] at h₁
    have h₂ := (div_le_iff₀ hy).mp ((le_max_right ‖y‖ (3*M/W y)).trans (le_of_not_ge hz))
    apply le_of_mul_le_mul_left _ (show 0 < 1+‖z‖ by positivity)
    exact h₁.trans (h₂.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      hy.le))
  push_neg at h
  exact ⟨0,fun y => (h y).trans (CapMass.cap_nonneg hf r 0)⟩

theorem curve_nonneg (S : Scheme b γ f) (i : ℕ) (hr : 0 < r) (hu : r ≤ 1) (ht : 0 ≤ t) :
    0 ≤ CapMass.path (S.path i) r t := by
  obtain ⟨x,hx⟩ := attained S i ht hr hu
  exact (CapMass.cap_nonneg (S.densities i ht) r x).trans_eq hx.eq.symm

theorem curve_le (S : Scheme b γ f) (i : ℕ) (hr : 0 < r) (hu : r ≤ 1) (ht : 0 ≤ t) :
    CapMass.path (S.path i) r t ≤ 1 := by
  obtain ⟨x,hx⟩ := attained S i ht hr hu
  exact hx.eq.trans_le ((le_abs_self _).trans (sample_unit (S.densities i ht) (CapMass.probe_cap hr) x))

theorem curve_change (S : Scheme b γ f) (i : ℕ) (hr : 0 < r) (hu : r ≤ 1)
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    CapMass.path (S.path i) r s - CapMass.path (S.path i) r t ≤ velocityL1 (S.path i s) (S.path i t) := by
  obtain ⟨x,hx⟩ := attained S i hs hr hu
  obtain ⟨y,hy⟩ := attained S i ht hr hu
  rw [CapMass.path,hx.eq,CapMass.path,hy.eq]
  exact (sub_le_sub_left (hy x) _).trans ((le_abs_self _).trans
    ((CapMass.probe_cap hr).sample_dist (S.densities i hs) (S.densities i ht) x))

theorem curve_lip (S : Scheme b γ f) (i : ℕ) (hr : 0 < r) (hu : r ≤ 1) :
    LipschitzOnWith ⟨S.modulus,S.modulus_pos.le⟩ (CapMass.path (S.path i) r) (Ici 0) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  rw [Real.dist_eq,Real.dist_eq,abs_le']
  change _ ≤ S.modulus * _ ∧ _ ≤ S.modulus * _
  refine ⟨(curve_change S i hr hu hs ht).trans (S.lipschitz i hs ht),?_⟩
  rw [neg_sub,abs_sub_comm]
  exact (curve_change S i hr hu ht hs).trans (S.lipschitz i ht hs)

theorem curve_deriv (S : Scheme b γ f) (i : ℕ) (hr : 0 < r) (hu : r ≤ 1) (ht : 0 < t)
    (hx : AtPeak (S.path i t) r x) (hd : DifferentiableAt ℝ (CapMass.path (S.path i) r) t) :
    deriv (CapMass.path (S.path i) r) t = CapMass.motion (S.law i) (exponent γ i) (S.path i t) x r := by
  have hm : IsLocalMin (fun a => CapMass.path (S.path i) r a - sample (CapMass.cap r) (S.path i a) x) t := by
    filter_upwards [Ici_mem_nhds ht] with a ha
    obtain ⟨z,hz⟩ := attained S i ha hr hu
    dsimp only [CapMass.path]
    rw [hx.eq,hz.eq,sub_self]
    exact sub_nonneg.mpr (hz x)
  exact sub_eq_zero.mp (hm.hasDerivAt_eq_zero
    (hd.hasDerivAt.sub (sampled_motion S i ht hr x)))

theorem curve_ae (S : Scheme b γ f) (i : ℕ) (hr : 0 < r) (hu : r ≤ 1) :
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∃ x, AtPeak (S.path i t) r x ∧
      deriv (CapMass.path (S.path i) r) t = CapMass.motion (S.law i) (exponent γ i) (S.path i t) x r := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    ae_restrict_of_ae (curve_lip S i hr hu).ae_differentiableWithinAt_of_mem_real]
    with t ht hd
  have ht' := mem_Ioi.mp ht
  have hh := (hd (mem_Ici.mpr ht'.le)).differentiableAt (Ici_mem_nhds ht')
  obtain ⟨x,hx⟩ := attained S i ht'.le hr hu
  exact ⟨x,hx,curve_deriv S i hr hu ht' hx hh⟩

end ApproximationCaps
end FengWangKac.Boltzmann.Continuation.Viscosity
