import FengWangKac.BoltzmannPacketCapArea
import FengWangKac.BoltzmannCriticalBandReturn

/-! # Moving small angular patches within a grazing ribbon -/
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
namespace RibbonPatch
open LocalMass.Interior CriticalBand Packets Sharp.Rosenthal
variable {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {η₁ η₂ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}

theorem on_sphere (hs : 0 < s) (hu : 2*s ≤ 1) (hc : arccos c ∈ Ioc s (2*s))
    (hc' : |c| ≤ 1) (ht : t ∈ Icc (0:ℝ) (s/2)) : ‖latitude c t‖ = 1 := by
  have hp : 1/2 ≤ 2/π := (le_div_iff₀ pi_pos).mpr (by linarith [pi_le_four])
  have he := hs.trans hc.1
  have hh : t ≤ sin (arccos c) := by
    refine le_trans ?_ (mul_le_sin he.le (hc.2.trans (hu.trans (by linarith [two_le_pi]))))
    linarith only [ht.2,hc.1,mul_le_mul_of_nonneg_right hp he.le]
  have hx : 0 ≤ 1 - c^2 - t^2 := by
    have h := sin_sq_add_cos_sq (arccos c)
    rw [cos_arccos (abs_le.mp hc').1 (abs_le.mp hc').2] at h
    linarith only [h,pow_le_pow_left₀ ht.1 hh 2]
  have he : ‖latitude c t‖^2 = 1 := by
    unfold latitude Packets.axis
    rw [norm_add_sq_real,norm_add_sq_real,inner_add_left]
    simp only [norm_smul,unit_norm,mul_one,Real.norm_eq_abs,sq_abs,sq_sqrt hx,
      real_inner_smul_left,real_inner_smul_right,
      (show ⟪(pole:Velocity),(equator:Velocity)⟫_ℝ = 0 from pole_equator),
      (show ⟪(pole:Velocity),(third:Velocity)⟫_ℝ = 0 from pole_third),
      (show ⟪(equator:Velocity),(third:Velocity)⟫_ℝ = 0 from equator_third)]
    ring
  nlinarith [norm_nonneg (latitude c t)]

def patch (I : Set ℝ) (e : Direction) (v : Velocity) (r : ℝ) :=
  {σ : Direction | arccos (dot e σ) ∈ I ∧ ‖(σ:Velocity)-v‖ ≤ r}

theorem patch_meas (hI : MeasurableSet I₁) (e : Direction) (v : Velocity) (r : ℝ) :
    MeasurableSet (patch I₁ e v r) :=
  (directions_meas e hI).inter (measurableSet_le
    (show Measurable (fun σ : Direction => ‖(σ:Velocity) - v‖) by fun_prop) measurable_const)

theorem move (hI : MeasurableSet I₁) (hs : 0 < s) (hu : 2*s ≤ 1)
    (hc : arccos (dot e e₁') ∈ Ioc s (2*s)) (b : Angular) (r : ℝ)
    (ht : t ∈ Icc (0:ℝ) (s/2)) :
    rays b e (patch I₁ e e₁' r) = rays b pole (patch I₁ pole (latitude (dot e e₁') t) r) := by
  obtain ⟨U,hu,hv⟩ := pair_frame ((unit_norm e).trans (unit_norm pole).symm)
    ((unit_norm e₁').trans (on_sphere hs hu hc (abs_dot _ _) ht).symm) (latitude_x (dot e e₁') t).symm
  have hx (σ : Direction) : dot pole (rotate U σ) = dot e σ := by
    change ⟪(pole:Velocity),frameMap U σ⟫_ℝ = _
    rw [← hu,LinearIsometryEquiv.inner_map_map]
    rfl
  have hy (σ : Direction) : rotate U σ ∈ patch I₁ pole (latitude (dot e e₁') t) r ↔ σ ∈ patch I₁ e e₁' r := by
    simp only [patch,mem_setOf_eq,hx]
    change (_ ∧ ‖frameMap U σ - latitude (dot e e₁') t‖ ≤ r) ↔ _
    rw [← hv,← map_sub,LinearIsometryEquiv.norm_map]
  rw [rays_apply b _ (patch_meas hI _ _ _),rays_apply b _ (patch_meas hI _ _ _),
    ← lintegral_indicator (patch_meas hI _ _ _),← lintegral_indicator (patch_meas hI _ _ _)]
  refine Eq.trans ?_ ((turn_preserving (frameMap U)).lintegral_comp_emb
    (turn (frameMap U)).measurableEmbedding _)
  apply lintegral_congr
  intro σ
  change _ = (patch I₁ pole (latitude (dot e e₁') t) r).indicator (fun x : Direction => ENNReal.ofReal (b (dot pole x))) (rotate U σ)
  by_cases h : σ ∈ patch I₁ e e₁' r
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem ((hy σ).mpr h),hx]
  rw [Set.indicator_of_notMem h,Set.indicator_of_notMem (mt (hy σ).mp h)]

end RibbonPatch
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
