import FengWangKac.BoltzmannClusterScale

/-! # A rare-event exponential estimate on balls with high occupancy -/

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

open Sharp.Rosenthal

theorem ShellDensity.rare_exp (h : ShellDensity f a m L)
    (hs : ClusterScale (crowdFactor a L) r) (hn : 0 < n) (he : 1 ≤ (n:ℝ)*r^16) :
    Expected (law (h.density.law : Measure Velocity) n)
      ((crowded (r^4) (r^10)).indicator (fun V => exp (n*ballMass (r^4) V))) (1/4) := by
  have hm : Measurable (fun V : Configuration n => exp (n*ballMass (r^4) V)) :=
    (measurable_const.mul (ballMass_measurable _)).exp
  have hi := (h.peak_exp (by positivity : 0 ≤ r^4) hn).scale (exp_pos (-((n:ℝ)*r^10))).le
  refine (hi.mono (hm.indicator (crowded_measurable _ _))
    (indicator_nonneg (fun _ _ => (exp_pos _).le)) ?_).trans (hs.discount he)
  intro V
  by_cases hv : V ∈ crowded (r^4) (r^10)
  · have hh : r^10 ≤ ballMass (r^4) V := hv
    rw [indicator_of_mem hv,← exp_add,exp_le_exp,← count_occupancy hn]
    unfold ballMass at *
    linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  rw [indicator_of_notMem hv]
  positivity

theorem ShellDensity.cluster_tail (h : ShellDensity f a m L)
    (hs : ClusterScale (crowdFactor a L) r) (hn : 0 < n) (he : 1 ≤ (n:ℝ)*r^16)
    (ht : r^10 ≤ τ) :
    (law (h.density.law : Measure Velocity) n).real (crowded (r^4) τ) ≤
      1/4 * exp (-((n:ℝ)*τ)) := by
  have hi := h.rare_exp hs hn he
  have hh (V : Configuration n) :
      (crowded (r^4) τ).indicator (fun _ => exp (n*τ)) V ≤
        (crowded (r^4) (r^10)).indicator (fun X => exp (n*ballMass (r^4) X)) V := by
    by_cases hv : V ∈ crowded (r^4) τ
    · have hx : τ ≤ ballMass (r^4) V := hv
      rw [indicator_of_mem hv,indicator_of_mem (show V ∈ crowded (r^4) (r^10) from ht.trans hx)]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg n))
    rw [indicator_of_notMem hv]
    exact indicator_nonneg (fun _ _ => (exp_pos _).le) _
  have hq := (integral_mono ((integrable_const _).indicator (crowded_measurable _ _))
    hi.integrable hh).trans hi.le
  rw [integral_indicator (crowded_measurable _ _),setIntegral_const,smul_eq_mul] at hq
  rwa [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]

theorem ShellDensity.sparse_prob (h : ShellDensity f a m L)
    (hs : ClusterScale (crowdFactor a L) r) (hn : 0 < n) (he : 1 ≤ (n:ℝ)*r^16) :
    3/4 ≤ (law (h.density.law : Measure Velocity) n).real (sparse (r^4) (r^10)) := by
  let μ := law (h.density.law : Measure Velocity) n
  have hsub : (sparse (n := n) (r^4) (r^10))ᶜ ⊆ crowded (r^4) (r^10) := by
    intro V hv
    change ¬ballMass (r^4) V ≤ 2*r^10 at hv
    change r^10 ≤ ballMass (r^4) V
    exact (le_mul_of_one_le_left (by positivity) one_le_two).trans (not_le.mp hv).le
  have hh := (measureReal_mono (μ := μ) hsub).trans ((h.cluster_tail hs hn he le_rfl).trans
    (mul_le_of_le_one_right (by norm_num) (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))))
  rw [measureReal_compl (sparse_measurable _ _),show μ.real Set.univ = 1 by simp [μ]] at hh
  change 3/4 ≤ μ.real (sparse (r^4) (r^10))
  linarith only [hh]

theorem RegularSlice.rare_exp (h : RegularSlice f a m L)
    (hs : ClusterScale (crowdFactor a L) r) (hn : 0 < n) (he : 1 ≤ (n:ℝ)*r^16) :
    Expected (law (h.density.law : Measure Velocity) n)
      ((crowded (r^4) (r^10)).indicator (fun V => exp (n*ballMass (r^4) V))) (1/4) :=
  ShellDensity.rare_exp h.shellDensity hs hn he

theorem RegularSlice.cluster_tail (h : RegularSlice f a m L)
    (hs : ClusterScale (crowdFactor a L) r) (hn : 0 < n) (he : 1 ≤ (n:ℝ)*r^16)
    (ht : r^10 ≤ τ) :
    (law (h.density.law : Measure Velocity) n).real (crowded (r^4) τ) ≤
      1/4 * exp (-((n:ℝ)*τ)) :=
  ShellDensity.cluster_tail h.shellDensity hs hn he ht

theorem RegularSlice.sparse_prob (h : RegularSlice f a m L)
    (hs : ClusterScale (crowdFactor a L) r) (hn : 0 < n) (he : 1 ≤ (n:ℝ)*r^16) :
    3/4 ≤ (law (h.density.law : Measure Velocity) n).real (sparse (r^4) (r^10)) :=
  ShellDensity.sparse_prob h.shellDensity hs hn he

end FengWangKac.Boltzmann
