import FengWangKac.BoltzmannWeakNeighborhoodStability
import FengWangKac.BoltzmannTailRegularityLate

/-! # Bounds and relaxation of every admissible global classical reference -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace BalanceTail.Neighborhood
open ThermalTail
open HighTail (index index_mem)
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}
open Partial
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}
open Relaxation
variable {u₀ : ℝ → Velocity → ℝ} {a₃ C₃ a₄ B₀ B₁ M₀ M₁ T₂ L₂ U₁ χ₀ : ℝ}
variable {γ₁ γ₂ γ₃ C₄ a₅ B₄ L₄ A₄ H₃ H₄ e₃ D₂ d₃ τ₃ K₃ : ℝ}
variable {q₀ q₁ q₂ : ℝ → Velocity → ℝ}
open LongTime

theorem reference (hf : Datum (q₀ 0) C a L) (hq : GlobalClassical b γ₁ q₀)
    (hb : PowerAngles b β ν₀ (π/2) l D) (h₁ : VerySoft γ₁)
    (hg : Fisher.SphereGap (unfolded b) Λ₀) (hd : γ₁^2 ≤ 4*Λ₀)
    (hc : γ₁+ν₀ ≤ -2) :
    Late.Bounded q₀ ∧ Tendsto (fun t => velocityL1 (q₀ t) (equilibriumDensity (q₀ 0)))
      atTop (𝓝 0) := by
  obtain ⟨S⟩ := scheme_exists hf hb h₁ hg hd hc
  obtain ⟨φ,u,hl⟩ := S.limit_exists
  have he (t) (ht : 0 ≤ t) : u t =ᵐ[volume] q₀ t := by
    obtain ⟨_,_,_,_,ht'⟩ := hq.estimates hf hb h₁ ht
    exact hl.agreement ht' rfl (right_mem_Icc.mpr ht)
  refine ⟨?_,(hl.relaxes hb).2.congr' ?_⟩
  · obtain ⟨T,hT,M,hM,hm⟩ := TailRegularity.eventual hl hb hc
    obtain ⟨_,K,_,_,hh⟩ := hq.estimates hf hb h₁ hT.le
    refine ⟨max K M,hM.trans_le (le_max_right _ _),fun t ht v => ?_⟩
    rcases le_total t T with hr|hr
    · exact ((hh.slice _ ⟨ht,hr⟩).bounds.upper_const _).trans (le_max_left _ _)
    obtain ⟨_,_,_,_,ht'⟩ := hq.estimates hf hb h₁ ht
    exact (hl.transfer ht' rfl (right_mem_Icc.mpr ht) (hm _ hr).2 v).trans (le_max_right _ _)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  apply integral_congr_ae
  filter_upwards [he t ht] with v hv
  rw [hv]

theorem margins (h₁ : VerySoft γ₁) (hn : 0 < ν₀) (hc : γ₁+ν₀ ≤ -2)
    (hp : 3 < P*(3+γ₁+ν₀)) (hq : P*(3+γ₁) < 3) :
    ∃ γ₀ γ₂, VerySoft γ₀ ∧ VerySoft γ₂ ∧ γ₀ < γ₁ ∧ γ₁ < γ₂ ∧
      γ₀+ν₀ < -2 ∧ 3 < P*(3+γ₀+ν₀) ∧ P*(3+γ₂) < 3 := by
  have hP : 0 < P := pos_of_mul_pos_left (by linarith only [hp] : 0 < P*(3+γ₁+ν₀))
    (by linarith only [h₁.1,hn])
  have ha := (div_lt_iff₀' hP).mpr hp
  have hb := (lt_div_iff₀' hP).mpr hq
  obtain ⟨γ₀,h₀,h₀'⟩ := exists_between
    (max_lt h₁.1 (show 3/P-3-ν₀ < γ₁ by linarith only [ha]))
  obtain ⟨γ₂,h₂,h₂'⟩ := exists_between
    (lt_min (by linarith only [hc,hn] : γ₁ < -2) (show γ₁ < 3/P-3 by linarith only [hb]))
  exact ⟨γ₀,γ₂,⟨(max_lt_iff.mp h₀).1,h₀'.le.trans h₁.2⟩,
    ⟨h₁.1.trans h₂,(lt_min_iff.mp h₂').1.le⟩,h₀',h₂,by linarith only [hc,h₀'],
    (div_lt_iff₀' hP).mp (by linarith only [(max_lt_iff.mp h₀).2]),
    (lt_div_iff₀' hP).mp (by linarith only [(lt_min_iff.mp h₂').2])⟩

end BalanceTail.Neighborhood
end FengWangKac.Boltzmann.Continuation.Viscosity
