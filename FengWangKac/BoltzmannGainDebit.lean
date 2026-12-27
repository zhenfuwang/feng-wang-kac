import FengWangKac.BoltzmannFourthTrial

/-! # The information-weighted error in the conditional fourth-root trial -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}
variable {hf : PositiveDensity f} {g₁ : Velocity → ℝ} {g₂ : Pair → ℝ}
variable {B₁ B₂ B₃ κ₀ : ℝ} {r₀ r₁ r₂ r₃ : ℝ}

structure FourthKernel (W : Rate) (f : Velocity → ℝ) (K R : ℝ) : Prop where
  bounded : W.pair.Bounded K
  finite : Integrable (gainQuotient W f R)
  zero : ∀ p, energy p ≤ R^2 → gainMarginal W f p.1 = 0 → averagedGain W f p = 0

theorem LogSlice.fourth_kernel (h : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ θ l D) (hR : 1 ≤ R) (ε : ℝ) :
    FourthKernel (largeCut b γ ε) f (largeFrequency b γ 1) R := by
  refine ⟨largeCut_bounded hb hγ ε,(h.quotient_bound hγ hb hR ε).integrable,?_⟩
  rintro ⟨v,w⟩ he hz
  have hu := h.local_gain hγ hb hR he ε
  dsimp only at hz
  rw [hz,mul_zero] at hu
  exact le_antisymm hu (averagedGain_nonneg _ h.density _)

def debitError (W : Rate) (f g₁ : Velocity → ℝ) (g₂ : Pair → ℝ) (R δ : ℝ) (p : Pair) :=
  δ * gainWeighted W f (revealedIncrement g₁ g₂) p +
    16/δ * gainQuotient W f R p + (-1) * (rootPenalty (g₁ p.1) * averagedGain W f p)

theorem Profile.debit_le (h : Profile F hf g₁ g₂) (hk : FourthKernel W f K R)
    (hδ : 0 < δ) :
    ∀ᵐ p ∂volume, fourthDebit (R^2) g₁ g₂ p * averagedGain W f p ≤
      debitError W f g₁ g₂ R δ p := by
  filter_upwards [(pairReference_ae hf).mp h.toTwoLabels.zeros] with p hp
  have hx := averagedGain_nonneg W hf p
  have hy := gainMarginal_nonneg W hf p.1
  have hf' := hf.pos p.2
  rw [fourthDebit,fourthTest,mul_comm,debitError,neg_one_mul,
    mul_comm (rootPenalty _),← sub_eq_add_neg]
  split_ifs with he
  · have hu : energy p ≤ R^2 := (le_add_of_nonneg_left zero_le_one).trans he
    have hz : gainMarginal W f p.1 * f p.2 = 0 → averagedGain W f p = 0 :=
      fun hz => hk.zero p hu ((mul_eq_zero.mp hz).resolve_right hf'.ne')
    rw [gainQuotient,if_pos hu,gainWeighted,mul_comm _ (gainMarginal _ _ _),
      mul_comm (revealedIncrement _ _ _),← mul_assoc (gainMarginal _ _ _)]
    exact fourth_young (h.na _) (h.na _) (fun e => hp (by rw [e,zero_mul]))
      hx (mul_nonneg hy hf'.le) hz hδ
  have hi := gainWeighted_nonneg W hf (J := revealedIncrement g₁ g₂)
    (fun _ => rootIncrement_nonneg _ _ _) p
  have hj := gainQuotient_nonneg W hf R p
  refine (tail_penalty (h.na _) (h.na _) hx).trans ?_
  exact (zero_sub _).symm.le.trans (sub_le_sub (by positivity) le_rfl)

theorem Profile.debit_bound (h : Profile F hf g₁ g₂) (hk : FourthKernel W f K R)
    {hn : 2 ≤ n} (ht : TrialTerms W F f hn) (hm : Measurable f) (hδ : 0 < δ) :
    Expected volume (debitError W f g₁ g₂ R δ)
    (δ * (nextPenalty W f g₁ g₂ - gainPenalty W f g₁) +
      16/δ * gainInformation W f R - gainPenalty W f g₁) := by
  obtain ⟨hi,he⟩ := h.penalty_increment hk.bounded ht hm
  obtain ⟨hj,hq⟩ := h.penalty_pair hk.bounded ht
  have hx : Expected volume (gainWeighted W f (revealedIncrement g₁ g₂))
      (nextPenalty W f g₁ g₂ - gainPenalty W f g₁) := ⟨hi,he.le⟩
  have hy : Expected volume (gainQuotient W f R) (gainInformation W f R) := ⟨hk.finite,le_rfl⟩
  have hz : Expected volume (fun p => (-1) * (rootPenalty (g₁ p.1) * averagedGain W f p))
      (-gainPenalty W f g₁) := ⟨hj.const_mul _,by rw [integral_const_mul,hq,neg_one_mul]⟩
  exact ((hx.scale hδ.le).add (hy.scale (by positivity : 0 ≤ 16/δ))).add hz

theorem Profile.fourth_recursion (h : Profile F hf g₁ g₂) (hk : FourthKernel W f K R)
    {hn : 2 ≤ n} (ht : TrialTerms W F f hn) (hm : Measurable f)
    (hg : TwoGaussians f c C a A) (hδ : 0 < δ) :
    trial W f n F ≤ fourthCost K (R^2) c C a A F f +
      (δ * (nextPenalty W f g₁ g₂ - gainPenalty W f g₁) +
        16/δ * gainInformation W f R - gainPenalty W f g₁) :=
  h.fourth_trial hk.bounded ht hm hg _ (h.debit_bound hk ht hm hδ) (h.debit_le hk hδ)

end FengWangKac.Boltzmann
