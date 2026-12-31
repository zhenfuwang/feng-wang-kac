import FengWangKac.BoltzmannCriticalTraceThreshold

/-! # Backward transfer with variable pressure and window length -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace CriticalTrace
open LocalMass LocalMass.Interior CapMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {π₁ : CapMass.Powers κ ν₀ j}
variable {P₃ : ℕ → ℝ} {d₂ b₁ V W₁ E Q Y₁ K₂ L₀ L₁ : ℝ}
open LocalMass.Kato

theorem prepare (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hg : Charges b ν₀ G) (hν : ν₀ < 1) (hk : 2 ≤ κ) (hu : κ ≤ 3)
    (he : κ = -(γ+ν₀)) (hT : 0 < T) (ha : a ∈ Ioc (0:ℝ) 1)
    (h₀ : Tilt (n+3) H) (hB : 0 ≤ B) (hp : 1 ≤ P)
    (hp' : 2*(1 + 8 * 48^(n+3) * B) ≤ P)
    (hd : 0 < δ) (hd' : δ ≤ T)
    (hδ : Kato.fee γ ν₀ G H P * δ ≤ 1/2)
    (hb' : Budget (u T) a κ B)
    (hl' : Light (u T) a κ (ε/(2*2^n)) n) :
    0 ≤ T-δ*a^ν₀ ∧ Window u T κ ν₀ a P δ ε n := by
  have hF := Kato.fee_nonneg S.soft (zero_le_one.trans hg.size)
    (zero_le_one.trans h₀.size) (zero_le_one.trans hp) ν₀
  have ha' := ha.1
  have hs : 0 ≤ T-δ*a^ν₀ :=
    sub_nonneg.mpr ((mul_le_of_le_one_right hd.le
      (Real.rpow_le_one ha'.le ha.2 hb.exponent.1.le)).trans (hd'))
  have hst : T-δ*a^ν₀ ≤ T := sub_le_self _ (by positivity)
  have hm : Kato.fee γ ν₀ G H P * (T-(T-δ*a^ν₀)) ≤ a^ν₀/2 := by
    rw [sub_sub_cancel,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hδ (Real.rpow_nonneg ha'.le ν₀)).trans_eq (by ring)
  have hw := Kato.backward hl hb hg hν hk hu he h₀ (by omega) hB hp' ha' hs hst hm hb'
  refine ⟨hs,?_⟩
  intro t ht
  have ht' := hs.trans ht.1
  have hκ : 0 < κ := by linarith
  refine ⟨(hw t ht).outer (hl.density t ht') hκ ha' le_rfl,?_⟩
  exact Light.transfer (hl.density _ ht') (hl.density _ hT.le) ha (show n ≤ n+3 by omega)
    (by omega) hl' (Kato.transfer hl hb hg hν hκ he h₀ (by omega) (zero_le_one.trans hp)
      ha' ht' ht.2 le_rfl
      ((mul_le_mul_of_nonneg_left (sub_le_sub_left ht.1 T) hF).trans hm)
      (fun z hz => hw z ⟨ht.1.trans hz.1,hz.2⟩))

theorem cancel (hd : 0 < d) (γ ν₀ G H P α δ : ℝ) :
    Kato.fee γ ν₀ G H (P*d^(-α)) * (δ*d^α) = Kato.fee γ ν₀ G H P * δ := by
  rw [Kato.fee,Kato.fee,Real.rpow_neg hd.le]
  have hp := Real.rpow_pos_of_pos hd α
  field_simp

end CriticalTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
