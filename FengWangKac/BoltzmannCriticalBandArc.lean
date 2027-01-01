import FengWangKac.BoltzmannCriticalBandChord

/-! # Angular mass returning to one prescribed radial interval -/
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
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}
namespace CriticalBand
variable {η₁ η₂ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
open LocalMass.Interior

theorem arc_length (hs : 0 < s) (hu : 2*s ≤ 1) (hd : 0 < d) (hr : 0 < r) (B : ℝ) :
    volume.real (arc s d r B) ≤ 32*r/d := by
  rcases (arc s d r B).eq_empty_or_nonempty with h|⟨a,ha⟩
  · rw [h,measureReal_empty]
    positivity
  have hi : arc s d r B ⊆ Icc (a-16*r/d) (a+16*r/d) := by
    intro t ht
    rcases le_total a t with hh|hh
    · have he := arc_diam hs hu hd ha ht hh
      exact ⟨(sub_le_self _ (by positivity)).trans hh,by linarith only [he]⟩
    have he := arc_diam hs hu hd ht ha hh
    exact ⟨by linarith only [he],hh.trans (le_add_of_nonneg_right (by positivity))⟩
  refine (measureReal_mono hi measure_Icc_lt_top.ne).trans ?_
  rw [Real.volume_real_Icc_of_le ((sub_le_self _ (by positivity)).trans
    (le_add_of_nonneg_right (by positivity)))]
  exact le_of_eq (by ring)

theorem arc_bound (hb : PowerAngles b β ν₀ (π/2) l D)
    (hs : 0 < s) (hu : 2*s ≤ 1) (hd : 0 < d) (hr : 0 < r) (B : ℝ) :
    (∫ t in arc s d r B, β t) ≤ D*s^(-1-ν₀)*(32*r/d) := by
  have hD := hb.upper_pos
  have hn := hb.exponent.1
  have h₀ : ∀ t ∈ arc s d r B, t ∈ Ioc 0 (π/2) :=
    fun t h => ⟨hs.trans h.1.1,h.1.2.trans (hu.trans (by linarith [two_le_pi]))⟩
  have h₁ (t) (ht : t ∈ arc s d r B) : β t ≤ D*s^(-1-ν₀) :=
    (hb.upper _ (h₀ t ht)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hs ht.1.1.le (by linarith : -1-ν₀ ≤ 0)) hD.le)
  have hi : IntegrableOn (fun _ => D*s^(-1-ν₀)) (arc s d r B) :=
    integrableOn_const (measure_ne_top_of_subset inter_subset_left measure_Ioc_lt_top.ne)
  have hj : IntegrableOn β (arc s d r B) := by
    refine hi.mono' hb.measurable.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (arc_meas _ _ _ _)] with t ht
    have hh := h₀ t ht
    have hx := (mul_pos hb.lower_pos (Real.rpow_pos_of_pos hh.1 _)).trans_le (hb.lower _ hh)
    rw [Real.norm_of_nonneg hx.le]
    exact h₁ t ht
  refine (setIntegral_mono_on hj hi (arc_meas _ _ _ _) h₁).trans ?_
  rw [setIntegral_const,smul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (arc_length hs hu hd hr B) (by positivity)

def filterArc (b : Angular) (e : Direction) (s d r B : ℝ) (σ : Direction) : ℝ :=
  b (dot e σ) * (arc s d r B).indicator (fun _ => (1:ℝ)) (bend e σ)

theorem filterArc_bound (hb : PowerAngles b β ν₀ (π/2) l D)
    (hs : 0 < s) (hu : 2*s ≤ 1) (hd : 0 < d) (hr : 0 < r) (B : ℝ) (e : Direction) :
    (∫ σ, filterArc b e s d r B σ ∂surface) ≤ D*s^(-1-ν₀)*(32*r/d) := by
  let q := (arc s d r B).indicator (fun _ => (1:ℝ))
  have hq : Measurable q := measurable_const.indicator (arc_meas _ _ _ _)
  have h : (fun t => β t*q t) = (arc s d r B).indicator β := by
    funext t
    by_cases ht : t ∈ arc s d r B <;> simp [q,ht]
  have he : arc s d r B ⊆ Ioc 0 (π/2) :=
    inter_subset_left.trans (Ioc_subset_Ioc hs.le (by linarith [two_le_pi]))
  refine (bend_formula hb e hq).trans_le ?_
  rw [h,integral_indicator (arc_meas _ _ _ _),Measure.restrict_restrict_of_subset he]
  exact arc_bound hb hs hu hd hr B

end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
