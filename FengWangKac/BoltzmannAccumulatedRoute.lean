import FengWangKac.BoltzmannAccumulatedTest

/-! # A logarithmic bound for a family of shrinking windows implies regularity -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace Accumulated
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
open BalanceTail
variable {z₃ E₀ W₁ N₀ G₁ P₃ P₄ : ℝ}
open CriticalTail (Ready)
variable {J₁ : Spin} {j₁ : ℕ} {a₃ a₄ a₅ h₀ χ₀ ι E₁ N₂ : ℝ}
open WindowMass LocalMass.Interior LocalMass.Kato
variable {F₁ Z₂ : ℝ → ℝ} {e W₂ D₂ X₁ H₃ ζ₀ : ℝ}

/-- Only a sequence of upper cutoffs U is required. The functions may depend on U. -/
def Route (u : ℝ → Velocity → ℝ) (γ j ν₀ T L₀ h η d K : ℝ) : Prop :=
  ∃ᶠ U in atTop, ∃ a > (0:ℝ), ∃ F₁, a ≤ rad η h (U^d) ∧
    Covers u γ j ν₀ T L₀ a F₁ ∧ K*(∫ t in (0:ℝ)..T, F₁ t) ≤ log U

theorem FrameData.sparse (D₃ : FrameData b u γ ν₀ l κ j Q R C η δ T H h U X)
    (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : e = ν₀/h) (hc : c = H*η^e) (hQ : Q = P+3) (hA : 0 < A)
    (hs : Route u γ j ν₀ T (H*ratio h ν₀) h η d (toll b Q C δ)) :
    CriticalWindow.Sparse u T P e c j d A := by
  have hj := one_pos.trans_le D₃.params.weight
  refine ⟨(3*j)⁻¹,by positivity,?_⟩
  apply (hs.and_eventually ((eventually_ge_atTop U).and (eventually_ge_atTop (c*X/A)))).mono
  rintro V ⟨⟨a,_,F₁,ha,hF,hc₀⟩,hu,hx⟩ M hM V₀ hV
  exact D₃.test hl hb he hc hQ hA hF hu ((div_le_iff₀' hA).mp hx) ha hc₀ hM hV

/-- At any singular time, every sufficiently deep cutoff costs at least a
fixed multiple of its logarithm on the corresponding family of windows. -/
theorem regularity (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) :
    ∃ L₀ > (0:ℝ), ∃ η > (0:ℝ), ∃ d > (0:ℝ), ∃ K > (0:ℝ), ∀ T > (0:ℝ),
      Route u γ (3/ν₀) ν₀ T L₀ (3+γ+ν₀) η d K → LocallyBounded u T := by
  have hn := hb.exponent.1
  have hν : ν₀ < 1 := by linarith only [hc,S.soft.1]
  let h := 3+γ+ν₀
  let P := 3/h
  let Q := P+3
  let e := P*ν₀/3
  let d := 1/e
  have hh : 0 < h := by unfold h; linarith only [S.soft.1,hn]
  have hP : 0 < P := by unfold P; positivity
  have hQ : 1 < Q := by unfold Q; linarith
  have ha : 0 < e := by unfold e; positivity
  have hd : 0 < d := by unfold d; positivity
  have hk : -2-γ < d*(P*ν₀/3) := by
    change -2-γ < (1/e)*e
    rw [div_mul_cancel₀ _ ha.ne']
    linarith only [S.soft.1]
  obtain ⟨R,hR,hr⟩ := CriticalTail.ready hl
  obtain ⟨C,η,δ,hp⟩ := WindowMass.parameters hb hν (show γ+(-γ-ν₀) = -ν₀ by ring) hR Q
  let H := WindowMass.delay b h ν₀ Q C
  have hH := WindowMass.delay_pos b hh hn hp.positive Q
  have hη := hp.level
  have hK := toll_pos b Q hp.positive hp.small
  obtain ⟨A,hA,ht⟩ := CriticalWindow.sparse_criterion hl hb hc hP (div_mul_cancel₀ _ hh.ne')
    (mul_pos hH (Real.rpow_pos_of_pos hη e)) hk
  refine ⟨H*ratio h ν₀,mul_pos hH (one_pos.trans (ratio_gt hh hn)),η,hη,d,hd,_,hK,?_⟩
  intro T hT hs
  obtain ⟨U,hU⟩ := Accumulated.frame hp hh (by unfold h; ring) hQ hn rfl hr hT
  exact (ht T hT).mp (hU.sparse hl hb (by unfold P; ring) rfl rfl hA hs)

end Accumulated
end FengWangKac.Boltzmann.Continuation.Viscosity
