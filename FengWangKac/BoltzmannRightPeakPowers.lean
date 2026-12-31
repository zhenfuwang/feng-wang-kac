import FengWangKac.BoltzmannRightPeakScale

/-! # Admissible exponents for one-sided mass improvement -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace RightPeak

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

structure Powers (γ ν₀ A : ℝ) where
  p : ℝ
  q : ℝ
  θ : ℝ
  δ : ℝ
  kinetic : γ+2 = -A
  pos : 0 < A
  sub : A < 1
  gain : A-ν₀ < p
  ppos : 0 < p
  psub : p < 1
  high : A < q
  qsub : q < 1
  gap : p*q < θ
  low : θ < A
  angle : ν₀ < δ
  balance : θ+δ = A

variable {P₂ : Powers γ ν₀ A}

theorem Powers.theta_pos (P₂ : Powers γ ν₀ A) : 0 < P₂.θ :=
  (mul_pos P₂.ppos (P₂.pos.trans P₂.high)).trans P₂.gap

theorem Powers.delta (P₂ : Powers γ ν₀ A) : P₂.δ ∈ Ioc (0:ℝ) 1 :=
  ⟨by linarith only [P₂.balance,P₂.low],by linarith only [P₂.balance,P₂.theta_pos,P₂.sub]⟩

theorem powers (hγ : VerySoft γ) (hν : 0 < ν₀) (he : A = -γ-2) (hc : ν₀ < A) :
    Nonempty (Powers γ ν₀ A) := by
  have ha := hν.trans hc
  have hu : A < 1 := by linarith [hγ.1]
  have hz := sub_pos.mpr hc
  obtain ⟨q,hq,hq'⟩ := exists_between hu
  have hq₀ := ha.trans hq
  have hh : A-ν₀ < (A-ν₀)/q :=
    (lt_div_iff₀ hq₀).mpr (mul_lt_of_lt_one_right hz hq')
  obtain ⟨p,hp,hp'⟩ := exists_between (lt_min hh (by linarith only [hu,hν] : A-ν₀ < 1))
  obtain ⟨θ,ht,ht'⟩ := exists_between ((lt_div_iff₀ hq₀).mp (hp'.trans_le (min_le_left _ _)))
  exact ⟨⟨p,q,θ,A-θ,by linarith,ha,hu,hp,hz.trans hp,hp'.trans_le (min_le_right _ _),
    hq,hq',ht,by linarith only [ht',hν],by linarith only [ht'],by ring⟩⟩

end RightPeak
end FengWangKac.Boltzmann.Continuation.Viscosity
