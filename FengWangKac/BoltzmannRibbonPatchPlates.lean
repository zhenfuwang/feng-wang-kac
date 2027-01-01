import FengWangKac.BoltzmannRibbonPatchVolume
import FengWangKac.BoltzmannRibbonPatchGlobal

/-! # Equivalence between two-scale excess and a purely spatial mass condition -/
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

/-- A test on spatial mass alone. The aspect ratio is fixed before
the radius and can be chosen separately at each tolerance. -/
def Plates (u : ℝ → Velocity → ℝ) (s T κ : ℝ) :=
  ∀ η > (0:ℝ), ∃ J ≥ (1:ℝ), ∀ r > (0:ℝ),
    ∀ᵐ t ∂volume.restrict (Ioc s T), ∀ x e, (∫ v in plate x e J r, u t v) ≤ η*J^2*r^κ

theorem plate_cost (hf : Density f) (hj : 1 ≤ J) (hr : 0 < r) (hd : 0 < δ)
    (h : Level f κ δ η J r) (x : Velocity) (e : Direction) :
    (∫ v in plate x e J r, f v) ≤ (π*4/3*504*δ+η)*J^2*r^κ := by
  let M := δ*r^(κ-3)
  have hM : 0 < M := by unfold M; positivity
  have hu : IntegrableOn (fun _ => M) (plate x e J r) :=
    integrableOn_const (measure_ne_top_of_subset inter_subset_left measure_closedBall_lt_top.ne)
  have he := Superlevel.excess_int hf hM.le
  have hv := integral_mono (hf.integrable.integrableOn (s := plate x e J r))
    (hu.add he.integrableOn) (fun v => show f v ≤ M + max (f v-M) 0 by
      linarith only [le_max_left (f v-M) 0])
  simp only [Pi.add_apply] at hv
  rw [integral_add hu he.integrableOn,setIntegral_const,smul_eq_mul] at hv
  refine (hv.trans (add_le_add (mul_le_mul_of_nonneg_right (plate_volume hj hr x e) hM.le)
    (h x e))).trans_eq ?_
  have hpow : r^3*r^(κ-3) = r^κ := by
    rw [← Real.rpow_natCast,← Real.rpow_add hr]
    push_cast
    rw [add_sub_cancel]
  unfold M
  linear_combination π*4/3*504*J^2*δ*hpow

theorem Thin.plates (h : Thin u s T κ) (hl : S.Limit φ u) (hs : 0 ≤ s) :
    Plates u s T κ := by
  intro η hη
  let δ := (η/2)/(π*4/3*504)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨J,hj,hh⟩ := h δ hd _ (half_pos hη)
  refine ⟨J,hj,fun r hr => ?_⟩
  filter_upwards [hh _ hr,ae_restrict_mem measurableSet_Ioc] with t ht ht'
  intro x e
  have he : π*4/3*504*δ + η/2 = η := by
    unfold δ
    rw [mul_div_cancel₀ _ (by positivity),add_halves]
  simpa only [he] using plate_cost (hl.density _ (hs.trans ht'.1.le)) hj hr hd ht x e

theorem Plates.thin (h : Plates u s T κ) (hl : S.Limit φ u) (hs : 0 ≤ s) :
    Thin u s T κ := by
  intro δ hd η hη
  obtain ⟨J,hj,hh⟩ := h _ hη
  refine ⟨J,hj,fun r hr => ?_⟩
  filter_upwards [hh _ hr,ae_restrict_mem measurableSet_Ioc] with t ht ht'
  intro x e
  have hf := hl.density _ (hs.trans ht'.1.le)
  have hm : 0 ≤ δ*r^(κ-3) := by positivity
  exact (integral_mono (Superlevel.excess_int hf hm).integrableOn
    hf.integrable.integrableOn (fun v => max_le (sub_le_self _ hm) (hf.nonneg v))).trans (ht x e)

end RibbonPatch
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
