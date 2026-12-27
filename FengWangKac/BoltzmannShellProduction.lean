import FengWangKac.BoltzmannMaskPrice

/-! # A summable entropy production estimate for an intermediate shell -/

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
variable {Z Y : Configuration n → ℝ}
variable {β : Fin n → Fin n → Configuration n → ℝ}
variable {B₀ : ℝ}
open Sums

theorem crowd_remainder (hn : 2 ≤ n) (hτ : 0 < τ) (ρ : ℝ) (W : Rate) (f : Velocity → ℝ)
    (V : Configuration n) :
    remainderStat (crowdMask ρ τ) W f V ≤
      (sparse ρ τ).indicator (fun X => |perParticle (centered W f) X|) V +
      |crowdWeight ρ τ V * sampleMean (projection W f) V| + |maskError ρ τ W f V| := by
  have he : remainderStat (crowdMask ρ τ) W f V =
      (1-crowdWeight ρ τ V) * perParticle (centered W f) V -
        crowdWeight ρ τ V * sampleMean (projection W f) V + maskError ρ τ W f V := by
    rw [remainderStat,maskError,perParticle_centered hn]
    ring
  rw [he,sub_eq_add_neg]
  refine add_le_add (add_le_add ?_ (neg_le_abs _)) (le_abs_self _)
  by_cases hv : V ∈ sparse ρ τ
  · rw [indicator_of_mem hv]
    have hu : crowdWeight ρ τ V ∈ Icc 0 1 := ramp_range _
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (sub_nonneg.mpr hu.2)).trans
      (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hu.1))
  rw [indicator_of_notMem hv,crowdWeight_one hτ hv,sub_self,zero_mul]

def shellCost (a m L B : ℝ) :=
  sparseCost a m L B + (meanCost (projectionFactor a m L B) + 5/4) +
    5 * shellFactor m L B + gainConstant m L B * (5/2)

theorem shellCost_pos (ha : 0 < a) (hL : 0 < L) (m : ℝ) (hB : 0 < B) :
    0 < shellCost a m L B := by
  have hs := sparseCost_pos ha hL m B
  have hp := meanCost_pos (projectionFactor a m L B)
  have hm := shellFactor_nonneg m L hB.le
  have hg := gainConstant_nonneg m L hB.le
  unfold shellCost
  positivity

theorem SoftPart.shell_production_of_input (h : SoftPart b γ W K) (hs : OnShell W (r^4))
    (hf : ShellInput W b f a m L) (hr : ClusterScale (crowdFactor a L) r)
    (hn : 2 ≤ n) (he : 1 ≤ (n:ℝ)*r^16) (hF : EntropyPair F (tensorDensity f))
    (hx : ExchangeableDensity F) (hi : FiniteProduction W F f k) :
    production W F f k ≤ shellCost a m L b.betaTwo * r * entropyScale F f := by
  have hn' : 0 < n := by omega
  have hp := hr.pos
  have hm := crowd_masks (n := n) (r^4) (r^10) W
  obtain ⟨h₁,h₂⟩ := h.masked_production_of_input hs.1 hf (pow_le_one₀ hp.le hr.small) hn hm
    hF.integrable_left hF.nonneg hx hi
  have hu := h.sparse_statistic_of_input hs hf hr hn he hF
  have hv := h.crowded_projection_of_input hs.1 hf hr hn' he hF
  have hw := h.mask_price_of_input hs hf hr hn he hF
  have hj := expected_upper hF ((hu.add hv).add hw) h₁
    (crowd_remainder hn (by positivity : 0 < r^10) (r^4) W f)
  have hk := hf.masked_close W hr hn he hF
  have hg := gainConstant_nonneg m L b.second_pos.le
  refine h₂.trans ((add_le_add hj (mul_le_mul_of_nonneg_left hk (by positivity))).trans ?_)
  have hd := entropyScale_nonneg hF
  have hb := shellFactor_nonneg m L b.second_pos.le
  have ha := meanCost_pos (projectionFactor a m L b.betaTwo)
  have hl (B : ℝ) (hB : 0 ≤ B) (d : ℕ) (hd' : d ≠ 0) :
      B*r^d*entropyScale F f ≤ B*r*entropyScale F f :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_of_le_one hp.le hr.small hd') hB) hd
  unfold shellCost
  linarith only [hl (meanCost (projectionFactor a m L b.betaTwo)+5/4) (by positivity) 3
    (by norm_num),hl (5*shellFactor m L b.betaTwo) (by positivity) 2 (by norm_num),
    hl (gainConstant m L b.betaTwo*(5/2)) (by positivity) 4 (by norm_num)]

theorem SoftPart.shell_production (h : SoftPart b γ W K) (hs : OnShell W (r^4))
    (hf : RegularSlice f a m L) (hr : ClusterScale (crowdFactor a L) r)
    (hn : 2 ≤ n) (he : 1 ≤ (n:ℝ)*r^16) (hF : EntropyPair F (tensorDensity f))
    (hx : ExchangeableDensity F) (hi : FiniteProduction W F f k) :
    production W F f k ≤ shellCost a m L b.betaTwo * r * entropyScale F f :=
  SoftPart.shell_production_of_input h hs (hf.shellInput h) hr hn he hF hx hi

end FengWangKac.Boltzmann
