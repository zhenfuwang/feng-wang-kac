import FengWangKac.BoltzmannFourthReversal

/-! # The fixed-law conditional trial with a signed gain bound -/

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

def fourthCost (K s c C a A : ℝ) (F : Configuration n → ℝ) (f : Velocity → ℝ) :=
  K * (incomingBound (1/4) F f + tailCost s c C a A F f)

theorem Profile.fourth_trial (h : Profile F hf g₁ g₂) (hw : W.pair.Bounded K)
    {hn : 2 ≤ n} (ht : TrialTerms W F f hn) (hm : Measurable f)
    (hg : TwoGaussians f c C a A) (s : ℝ) (hi : Expected volume J B)
    (he : ∀ᵐ p ∂volume, fourthDebit s g₁ g₂ p * averagedGain W f p ≤ J p) :
    trial W f n F ≤ fourthCost K s c C a A F f + B := by
  have hj := h.fourth_test_int hw ht hm s hi.integrable he
  have hk : Integrable
      (fun z : Event => fourthDebit s g₁ g₂ z.1 * outgoingMass f z) W.pair.law := by
    simp only [fourthDebit,sub_mul]
    exact hj.sub (h.mixed_sum_int hw ht)
  obtain ⟨ha,hb⟩ := gain_weighted hk
  have hd : Expected W.pair.law (fun z => fourthDebit s g₁ g₂ z.1 * outgoingMass f z)
      B := ⟨hk,hb.le.trans ((integral_mono_ae ha hi.integrable he).trans hi.le)⟩
  obtain ⟨hr,hr'⟩ := h.reversal_cancel hw hj
  have hu := ((h.incoming_fourth hg hw s).add hd).add (show Expected _ _ 0 from ⟨hr,hr'.le⟩)
  rw [add_zero] at hu
  exact (h.trial_le hw ht hu.integrable (ae_of_all _ (h.fourth_flux hg s))).trans hu.le

theorem Profile.coarse_trial (h : Profile F hf g₁ g₂) (hw : W.pair.Bounded K)
    {hn : 2 ≤ n} (ht : TrialTerms W F f hn) (hm : Measurable f)
    (hg : TwoGaussians f c C a A) :
    trial W f n F ≤ fourthCost K 0 c C a A F f - gainPenalty W f g₁ := by
  obtain ⟨hi,he⟩ := h.penalty_pair hw ht
  have hn : Expected volume (fun p => -(rootPenalty (g₁ p.1) * averagedGain W f p))
      (-gainPenalty W f g₁) := ⟨hi.neg,by rw [integral_neg,he]⟩
  rw [sub_eq_add_neg]
  refine h.fourth_trial hw ht hm hg 0 hn (ae_of_all _ fun p => ?_)
  rw [fourthDebit,fourthTest,if_neg (pairSize_pos p).not_ge,mul_comm,
    mul_comm (rootPenalty _)]
  exact tail_penalty (h.na _) (h.na _) (averagedGain_nonneg W hf _)

end FengWangKac.Boltzmann
