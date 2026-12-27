import FengWangKac.BoltzmannThermalLimit

/-! # Short-time entropy and the drop from the initial thermal entropy -/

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
variable {g : Velocity → ℝ} {v w ξ η : Velocity}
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
variable {Φ Ψ : Configuration n → ℝ} {U₀ D₀ M₀ R₀ K₁ K₂ : ℝ}
variable {χ ψ₀ : Pair → ℝ} {e₀ : ℝ} {ζ₀ : Direction → ℝ}

def shortConstant (C a L B : ℝ) :=
  4*(36*L^2*B)*shortMomentBound C a * exp (shortExponent L B)

namespace LogSlice

theorem short_drop (hf : LogSlice f c C a A L) (hn : 2 ≤ n) (hw : W.pair.Bounded K)
    (hγ : VerySoft γ) (hb : b.Folded) (hd : ∀ z, W z ≤ full b γ z)
    (ht : t ∈ Icc 0 1) :
    let X := hf.datum.boundedFlow hn hw t
    let D := thermalDrop (hf.datum.initial n) X
    0 ≤ D ∧ normalizedEntropy X (tensorDensity f) + D ≤ shortConstant C a L b.betaTwo * t := by
  intro X D
  let U := ∫ v, f v * softMoment γ v
  let q := 4*(36*L^2*b.betaTwo)
  let E := exp (shortExponent L b.betaTwo)
  have hp : 0 ≤ q := by unfold q; have := b.second_pos; positivity
  have ht₀ := hf.conditional_origin hn hw
  have hm := hf.portion_moment hγ hn
  have hh := hf.reference_limit hn hw ht.1 hf.density hf.bounds
  have hD := hf.drop_limit hn hw ht.1
  have hu := (hf.datum.retained_one hn).eventually (lt_mem_nhds zero_lt_one)
  constructor
  · refine ge_of_tendsto hD ?_
    filter_upwards [hu] with m ho
    have hx := hf.datum.portion_law hf.density hf.bounds ho
    exact mul_nonneg ho.le (hx.thermal_balance (lowEnergy_sector m n) hn hw ht.1).2.2
  refine le_trans (b := q * U * E * t) ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hf.initial_moment hγ).2 hp) (exp_pos _).le) ht.1)
  have h₂ := ht₀.const_mul 2
  have hv := h₂.add ((((hm.add h₂).const_mul q).mul_const E).mul_const t)
  simp only [mul_zero,add_zero,zero_add] at hv
  refine le_of_tendsto_of_tendsto (hh.add hD) hv ?_
  filter_upwards [hu] with m ho
  have hx := hf.datum.portion_law hf.density hf.bounds ho
  have hs := hx.short_entropy (lowEnergy_sector m n) hn hw hγ hb hd hf ht
  rw [← mul_add]
  refine (mul_le_mul_of_nonneg_left hs ho.le).trans_eq ?_
  unfold E q
  ring

theorem short_initial (hf : LogSlice f c C a A L) (hn : 2 ≤ n) (hw : W.pair.Bounded K)
    (hγ : VerySoft γ) (hb : b.Folded) (hd : ∀ z, W z ≤ full b γ z) (ht : t ∈ Icc 0 1) :
    normalizedEntropy (hf.datum.boundedFlow hn hw t) (tensorDensity f) ≤
      shortConstant C a L b.betaTwo * t := by
  have hh := hf.short_drop hn hw hγ hb hd ht
  exact (le_add_of_nonneg_right hh.1).trans hh.2

theorem short_noncutoff (hf : LogSlice f c C a A L) (hn : 2 ≤ n)
    (hγ : VerySoft γ) (hb : b.Folded) (ht : t ∈ Icc 0 1) :
    EntropyPair (hf.datum.solution hn hb hγ.nonpos t) (tensorDensity f) ∧
      normalizedEntropy (hf.datum.solution hn hb hγ.nonpos t) (tensorDensity f) ≤
        shortConstant C a L b.betaTwo * t := by
  refine hf.datum.entropy_limit hn hb hγ.nonpos ht.1 (Q := fun _ => f) hf.density
    (fun _ => tendsto_const_nhds) ?_ tendsto_const_nhds
  filter_upwards with ε
  have hw := cutoff_frequency hb hγ.nonpos (radius ε).property.1 (radius ε).property.2
  exact ⟨(hf.datum.bounded_law hn hw ht.1).entropy_pair hf.density hf.bounds,
    hf.short_initial hn hw hγ hb (cutoff_le b γ (radius ε)) ht⟩

end LogSlice

end FengWangKac.Boltzmann
