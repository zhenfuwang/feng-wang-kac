import FengWangKac.BoltzmannHighQuota

/-! # Exceptional fractions under the independent and interacting laws -/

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

theorem BandBounds.rare_exp (h : BandBounds W f m δ s B) (hn : 0 < n)
    (he : 1 ≤ (n:ℝ)*bandTail δ m^8) :
    Expected (law (h.density.law : Measure Velocity) n)
      ((highRare m (bandQuota δ B m)).indicator (fun V => exp (δ*m*(n*highFraction m V))))
      (1/4) := by
  have hp := h.decay
  have hm : 0 < m := one_pos.trans_le h.level
  have hi := (h.fraction_exp hn).scale (exp_pos (-(δ*m*(n*bandQuota δ B m)))).le
  refine (hi.trans (h.discount he)).mono (Measurable.indicator (by fun_prop)
    (highRare_measurable _ _)) (indicator_nonneg (fun _ _ => (exp_pos _).le)) ?_
  intro V
  by_cases hv : V ∈ highRare m (bandQuota δ B m)
  · have hh : bandQuota δ B m ≤ highFraction m V := hv
    rw [indicator_of_mem hv,← exp_add,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ δ*m*(n:ℝ))]
  rw [indicator_of_notMem hv]
  positivity

theorem BandBounds.good_prob (h : BandBounds W f m δ s B) (hn : 0 < n)
    (he : 1 ≤ (n:ℝ)*bandTail δ m^8) :
    3/4 ≤ (law (h.density.law : Measure Velocity) n).real (highGood m (bandQuota δ B m)) := by
  let μ := law (h.density.law : Measure Velocity) n
  let τ := bandQuota δ B m
  have hτ := bandQuota_pos h.decay h.pos.le m
  have hm := (highGood_measurable (n := n) m τ).compl
  have hi := h.rare_exp hn he
  have hh (V : Configuration n) :
      (highGood m τ)ᶜ.indicator (fun _ => (1:ℝ)) V ≤
        (highRare m τ).indicator (fun X => exp (δ*m*(n*highFraction m X))) V := by
    by_cases hv : V ∈ (highGood m τ)ᶜ
    · change ¬ highFraction m V ≤ 2*τ at hv
      have hx : τ ≤ highFraction m V :=
        (le_mul_of_one_le_left hτ.le one_le_two).trans (not_le.mp hv).le
      rw [indicator_of_mem (show V ∈ (highGood m τ)ᶜ from hv),
        indicator_of_mem (show V ∈ highRare m τ from hx)]
      exact one_le_exp_iff.mpr (mul_nonneg (mul_nonneg h.decay.le (zero_le_one.trans h.level))
        (mul_nonneg (Nat.cast_nonneg _) (highFraction_nonneg _ _)))
    rw [indicator_of_notMem hv]
    exact indicator_nonneg (fun _ _ => (exp_pos _).le) _
  have hq := (integral_mono ((integrable_const _).indicator hm) hi.integrable hh).trans hi.le
  rw [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one,
    measureReal_compl (highGood_measurable _ _),show μ.real Set.univ = 1 by simp [μ]] at hq
  change 3/4 ≤ μ.real (highGood m τ)
  linarith only [hq]

theorem BandBounds.rare (h : BandBounds W f m δ s B) (hn : 0 < n)
    (he : 1 ≤ (n:ℝ)*bandTail δ m^8) (hF : EntropyPair F (tensorDensity f)) :
    Expected (ParticleFisher.law F) ((highRare m (bandQuota δ B m)).indicator (highFraction m))
      ((1+1/4)/(δ*m)*entropyScale F f) :=
  normalized_gibbs hn h.density hF (mul_pos h.decay (one_pos.trans_le h.level))
    (highRare_measurable _ _) (measurable_highFraction _) (highFraction_nonneg _)
    (by norm_num) (h.rare_exp hn he)

theorem BandBounds.all_high (h : BandBounds W f m δ s B) (hn : 0 < n)
    (he : (n:ℝ)*bandTail δ m^8 ≤ 1) (hF : EntropyPair F (tensorDensity f)) :
    Expected (ParticleFisher.law F) (highFraction m) ((1+exp B)/(δ*m)*entropyScale F f) := by
  have hd := h.decay
  have hm : 0 < m := one_pos.trans_le h.level
  have hx : n*(B*bandTail δ m^14) ≤ B := by
    rw [mul_left_comm]
    refine mul_le_of_le_one_right h.pos.le (le_trans ?_ he)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (bandTail_pos _ _).le
      (bandTail_le hd h.level) (by decide)) (Nat.cast_nonneg _)
  rw [← indicator_univ (highFraction m)]
  refine normalized_gibbs hn h.density hF (mul_pos hd hm) MeasurableSet.univ
    (measurable_highFraction _) (highFraction_nonneg _) (exp_pos _).le ?_
  rw [indicator_univ]
  refine ((h.fraction_exp hn).trans (exp_le_exp.mpr hx)).mono (by fun_prop)
    (fun _ => (exp_pos _).le) ?_
  intro V
  rw [exp_le_exp]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) one_le_two)
    (mul_nonneg (Nat.cast_nonneg _) (highFraction_nonneg _ _))

end FengWangKac.Boltzmann
