import FengWangKac.BoltzmannTransverseMassAbsorb
import FengWangKac.BoltzmannCapMassGrowth

/-! # A supply of separated partners from a coarse ball bound -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Transverse
open Fisher.LocalCap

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
variable {Ω Ω' : Set Velocity} {u₁ u₂ e₁' e₂' : Velocity} {a₂ b₂ c₂ h₃ : ℝ}
variable {G₁ G₂ G₃ : ℝ} {μ : Measure Velocity}

def Bulk (f : Velocity → ℝ) (R : ℝ) : Prop :=
  3/4 ≤ ∫ w in closedBall (0:Velocity) R, f w

structure Partners (f g : Velocity → ℝ) (x : Velocity) (X M B j ρ : ℝ) : Prop
    extends Distribution g x (M*X) B j ρ where
  minor : ∀ w, g w ≤ f w
  amount : 1/2 ≤ ∫ w, g w
  radius : 1 ≤ M
  size : 1 ≤ X
  away : ∀ w, 0 < g w → X/M ≤ ‖x-w‖

theorem selection (hR : 1 ≤ R) (hB : 1 ≤ B) (hj : 2 < j) :
    ∃ M ≥ (1:ℝ), ∃ δ > (0:ℝ), ∀ ⦃f : Velocity → ℝ⦄ ⦃ρ : ℝ⦄,
      Density f → Bulk f R → ρ ≤ δ →
      (∀ t > (0:ℝ), ρ ≤ t → ∀ y, (∫ w in closedBall y t, f w) ≤ B*t^j) →
      ∀ x, ∃ g, Partners f g x (1+‖x‖) M B j ρ := by
  let δ := 1/(4*B)
  let M := (2+R)/δ
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hm : 2+R ≤ M := le_div_self (by positivity) hd hd'
  have hM : 1 ≤ M := by linarith
  refine ⟨M,hM,δ,hd,?_⟩
  intro f ρ hf hR' hρ hg x
  let Ω := closedBall (0:Velocity) R \ closedBall x δ
  have ho : MeasurableSet Ω := measurableSet_closedBall.diff measurableSet_closedBall
  let g := Ω.indicator f
  have hl : ∀ w, g w ≤ f w := fun _ => indicator_le_self' (fun _ _ => hf.nonneg _) _
  have hp : ∀ w, 0 ≤ g w := fun _ => indicator_nonneg (fun _ _ => hf.nonneg _) _
  have hmem (w) (hw : 0 < g w) : w ∈ Ω := by
    by_contra he
    rw [show g = Ω.indicator f from rfl,indicator_of_notMem he] at hw
    exact lt_irrefl _ hw
  have hx : 1 ≤ 1+‖x‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hi := hf.integrable.indicator ho
  refine ⟨g,⟨one_le_mul_of_one_le_of_one_le hM hx,zero_lt_one.trans_le hB,hj,
    hf.measurable.indicator ho,hp,⟨hi,(integral_mono hi hf.integrable hl).trans_eq hf.mass⟩,?_,?_⟩,
    hl,?_,hM,hx,?_⟩
  · intro w hw
    have hh := mem_closedBall_zero_iff.mp (hmem w hw).1
    nlinarith only [hh,norm_sub_le x w,hm,mul_le_mul_of_nonneg_right hM (norm_nonneg x)]
  · intro t ht hρ' y
    exact (setIntegral_mono hi.integrableOn hf.integrable.integrableOn hl).trans (hg t ht hρ' y)
  · have h₀ := (hg δ hd hρ x).trans (mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_exponent_ge hd hd' (by linarith : 1 ≤ j)).trans_eq
        (Real.rpow_one δ)) (zero_le_one.trans hB))
    have ha : B*δ = 1/4 := by unfold δ; field_simp
    have hb : (∫ w in closedBall (0:Velocity) R, f w) ≤
        ∫ w, g w + (closedBall x δ).indicator f w := by
      rw [← integral_indicator measurableSet_closedBall]
      refine integral_mono (hf.integrable.indicator measurableSet_closedBall)
        (hi.add (hf.integrable.indicator measurableSet_closedBall)) ?_
      intro w
      dsimp only
      by_cases hw : w ∈ closedBall x δ
      · rw [indicator_of_mem hw]
        exact (indicator_le_self' (fun _ _ => hf.nonneg _) _).trans (le_add_of_nonneg_left (hp w))
      simp [g,Ω,indicator,hw]
    rw [integral_add hi (hf.integrable.indicator measurableSet_closedBall),
      integral_indicator measurableSet_closedBall] at hb
    unfold Bulk at hR'
    linarith only [h₀,ha,hb,hR']
  intro w hw
  obtain ⟨hu,hv⟩ := hmem w hw
  rw [mem_closedBall_zero_iff] at hu
  rw [mem_closedBall,dist_comm,dist_eq_norm,not_le] at hv
  rw [div_le_iff₀ (by positivity),show M = _ from rfl,← mul_div_assoc,le_div_iff₀ hd]
  have h₁ := norm_sub_norm_le x w
  nlinarith only [mul_le_mul_of_nonneg_right h₁ hd.le,mul_le_mul_of_nonneg_right hu hd.le,
    mul_le_mul_of_nonneg_right hd' (norm_nonneg (x-w)),
    mul_le_mul_of_nonneg_left hv.le (show 0 ≤ 1+R by positivity)]

end LocalMass.Transverse
end FengWangKac.Boltzmann.Continuation.Viscosity
