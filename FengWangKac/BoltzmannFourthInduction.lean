import FengWangKac.BoltzmannCarriedAverage

/-! # Iteration of the fourth-root trial down to two remaining labels -/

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
variable {N m₀ k₀ j₀ l₀ : ℕ} {U₁ : Configuration 1 → ℝ}
variable {Q : Configuration m₀ → ℝ}
variable {g₁' : Velocity → ℝ} {g₂' : Pair → ℝ}

theorem fourth_induction (hf : PositiveDensity f) (hm : Measurable f)
    (hg : TwoGaussians f c C a A) (hk : FourthKernel W f K R)
    (hr : (n:ℝ) ≤ r) (hl : TrialLaw W F f) :
    trialEstimate W hf (fourthScale K c C a A) r (n-1) (exp (-(a/4)*R^2))
      (gainInformation W f R) n F := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro g₁ g₂ h
    have hn := hl.count
    have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hr' : 1 ≤ r := by linarith only [hr,hn']
    have hx := blockD_nonneg h.particle hf (show 1 ≤ n by omega)
    have hd := gainPenalty_nonneg W hf g₁
    have hs := fourthScale_nonneg hk.bounded.nonneg hg.decay hg.exponent c C
    by_cases h₂ : n = 2
    · rw [show (n:ℝ)-1=1 by rw [h₂]; norm_num]
      exact carried_base hs hr' (exp_pos _).le (gainInformation_nonneg W hf R) hd hx
        (blockD_le_full hl.symmetric h.particle hf (by omega))
        ((h.coarse_trial hk.bounded hl.terms hm hg).trans
          (sub_le_sub (h.coarse_cost hl.symmetric hk.bounded hg) le_rfl))
    have ht : 2 ≤ (n:ℝ)-1 := by
      have hu : (3:ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
      linarith only [hu]
    have hi : 0 < ((n:ℝ)-1)/16 := by linarith only [ht]
    have he := h.fourth_recursion hk hl.terms hm hg hi
    have hh := h.fourth_cost hk.bounded hg (R^2) hr'
    refine carried_step hs ht (by linarith only [hr]) hd
      (h.penalty_monotone hk.bounded hl.terms hm) hx h.info_nonneg
      (he.trans (add_le_add hh le_rfl)) ?_
    refine h.average_carried hl hm hk.bounded
      (splitAt (show 1 ≤ n by omega)) (by omega) ?_
    intro Q hQ
    have hl' : ((n-1 : ℕ) : ℝ) ≤ r := (Nat.cast_le.mpr (Nat.sub_le n 1)).trans hr
    have hu := ih (n-1) (by omega) hl' hQ
    rwa [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at hu

theorem LogProduction.fourth (hp : LogProduction W F f k) (he : ExchangeableDensity F)
    (hF : EntropyPair F (tensorDensity f)) (hn : 2 ≤ n)
    (hf : PositiveDensity f) (hm : Measurable f) (hg : TwoGaussians f c C a A)
    (hk : FourthKernel W f K R) :
    let M := fourthScale K c C a A
    production W F f k ≤ 6*M*normalizedEntropy F (tensorDensity f) +
      M*exp (-(a/4)*R^2) + (2*M + 256*gainInformation W f R)/n := by
  intro M
  obtain ⟨a₁,a₂,h⟩ := profile_exists he hF hf hn
  have hi := fourth_induction hf hm hg hk (r := n) le_rfl (hp.trial_law he hF hn) a₁ a₂ h
  rw [trial_eq W hn he hf k,totalEntropy_eq (by omega : 0 < n)] at hi
  exact carried_finish (fourthScale_nonneg hk.bounded.nonneg hg.decay hg.exponent c C)
    (by exact_mod_cast hn : (2:ℝ) ≤ n) (gainPenalty_nonneg _ hf _)
    (blockD_nonneg hF hf (by omega)) (convex_blocks he hF hf hn).nonneg (exp_pos _).le hi

end FengWangKac.Boltzmann
