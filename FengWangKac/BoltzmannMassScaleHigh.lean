import FengWangKac.BoltzmannMassScaleSplit

/-! # Weak spatial norms above the kinetic loss exponent -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace MassTime
open RightPeak CapMass LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial Comparison
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {P₂ : RightPeak.Powers γ ν₀ A}
variable {P₃ : ℕ → ℝ} {d₂ b₁ V W₁ E Q Y₁ K₂ L₀ L₁ : ℝ}
namespace MorreyTest
open LogPeak
variable {c₁ c₂ d₃ t₁ r₁ N₁ B₁ P₄ Y₂ : ℝ}

theorem high_concentration (hl : S.Limit φ u) (ht : 0 ≤ t)
    (ha : a ∈ Ioc (0:ℝ) 1) (hp : 2 ≤ P) (he : a*P = P-3)
    (hz : 0 < Z) (h : High (u t) P Z) :
    Concentration (u t) a (max (LogPeak.size f) (exp 1*(Packets.radialMass 0+2))) Z := by
  have hf := hl.density _ ht
  intro R hr w
  have hr' := hr.1
  have hx := mul_pos hz hr'
  have hs : 0 < (Z*R)^a := by positivity
  rcases le_total 1 (Z*R) with h₁|h₁
  · have h₂ := mul_le_mul_of_nonneg_left (average_ceiling hl ht hr' w) (exp_pos 1).le
    rw [← mul_assoc] at h₂
    exact h₂.trans (mul_le_mul_of_nonneg_right
      (((le_max_left _ _).trans (le_max_left _ _)).trans
        (le_mul_of_one_le_right (le_trans (LogPeak.size_pos f).le (le_max_left _ _))
          (Real.one_le_rpow h₁ ha.1.le))) (sq_nonneg _))
  let L := (Z*R)^a/R
  have hL : Z ≤ L := by
    unfold L
    rw [le_div_iff₀ hr']
    simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_ge hx h₁ ha.2)
  have h₃ := BalanceTail.integrate hf (hz.trans_le hL) hp (by positivity : 0 ≤ Z^(P-3))
    (fun M hM => by rw [HighTail.size_volume hf]; exact h _ (hL.trans hM))
  rw [mul_assoc,relative_power hz hr' he] at h₃
  have h₄ := (average_excess hf (hz.trans_le hL) hr' w).trans (add_le_add le_rfl h₃)
  refine (mul_le_mul_of_nonneg_left h₄ (exp_pos _).le).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_max_right _ _) hs.le) (sq_nonneg _))
  unfold L
  field_simp

theorem high_regular (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (hs : 0 < s) (ht : s < T)
    (hp : 3/(3+γ) < P) (hm : Measurable Z₁) (hz : ∀ t, 0 < Z₁ t)
    (hu : ∀ᵐ t ∂volume.restrict (Ioc s T), High (u t) P (Z₁ t))
    (h : LogCost s T (-γ-2) Z₁) :
    Icc s T ⊆ smoothTimes u := by
  have h₁ := (div_lt_iff₀ (by linarith [S.soft.1])).mp hp
  have hP := lt_trans (show 0 < 3/(3+γ) by
    exact div_pos (by norm_num) (by linarith [S.soft.1])) hp
  let a := (P-3)/P
  have h₀ : -γ-2 < a := (lt_div_iff₀ hP).mpr (by linarith)
  have ha : a ∈ Ioc (0:ℝ) 1 :=
    ⟨by linarith [hb.exponent.1],(div_le_one hP).mpr (by linarith)⟩
  have he : a*P = P-3 := div_mul_cancel₀ _ hP.ne'
  have hp' : 2 ≤ P := by linarith [mul_pos ha.1 hP]
  have hh := hu.and (ae_restrict_mem measurableSet_Ioc)
  exact MorreyTest.regular hl hb hc hs ht h₀ hm hz (hh.mono fun t h =>
    high_concentration hl (hs.le.trans h.2.1.le) ha hp' he (hz t) h.1) h

end MorreyTest
end MassTime
end FengWangKac.Boltzmann.Continuation.Viscosity
