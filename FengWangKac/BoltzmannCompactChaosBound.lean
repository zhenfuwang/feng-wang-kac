import FengWangKac.BoltzmannCompactChaosZero

/-! # A time-independent bound for each particle count on compact intervals -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.CompactChaos
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity Partial Partial.Smoothing
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Terminal Appendix

theorem diameter (hf : PositiveDensity f) (hg : PositiveDensity g) : velocityL1 f g ≤ 2 := by
  have hi := hf.integrable
  have hj := hg.integrable
  refine (integral_mono (hi.sub hj).abs (hi.add hj) (fun v => ?_)).trans_eq ?_
  · simp only [Pi.sub_apply, Pi.add_apply]
    exact abs_le.mpr ⟨by linarith [hf.pos v], by linarith [hg.pos v]⟩
  simp only [Pi.add_apply]
  rw [integral_add hi hj,hf.mass,hg.mass,one_add_one_eq_two]

theorem bounded (hP : P.Limit φ u) (hf : Datum f C a L) (hb : b.Folded)
    (hγ : VerySoft γ) (hT : 0 ≤ T) (hn : 2 ≤ n) :
    ∃ R, FiniteRate (particles hf.slice hb hγ n) (version P φ) T R := by
  obtain ⟨d,hd,A,hA,hl⟩ := version_floor P φ hT
  obtain ⟨c',C',a',A',hg⟩ := thermal_stationary zero_lt_one (0:Velocity)
  have hi := increment_pos hg.bounds.decay hA
  have he := expense_pos hg.bounds.decay hA C' d
  refine ⟨(1+1/LongTime.increment a' A) * stationaryAt (particles hf.slice hb hγ)
      (thermal 1 (0:Velocity)) n 0 + expense C' a' d A * √2,
    finite_rate hT (fun t ht => (law hf.slice hb hγ hn ht.1).symmetric)
      (fun t ht => version_density hP ht.1) (fun t ht => ?_)⟩
  have hx : Floor (version P φ t) d A := ⟨hd,hA,hl t ht⟩
  obtain ⟨hF,hk⟩ := compare (n := n) (by omega) hg.density (version_density hP ht.1)
    (upper_datum hg.density hg.bounds) hx (hg.finite hf.slice hb hγ hn ht.1)
  exact ⟨hF,hk.trans (add_le_add (mul_le_mul_of_nonneg_left
    (stationary_mono hf.slice hb hγ hg hn (mem_Ici.mpr le_rfl) ht.1 ht.1) (by positivity))
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (diameter (version_density hP ht.1) hg.density)) he.le))⟩

theorem closed (hP : P.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hd : DenseTimes (particles hf.slice hb.folded hγ) (version P φ))
    (hT : 0 ≤ T) : ClosedChaos (particles hf.slice hb.folded hγ) (version P φ) T := by
  refine ⟨fun n hn => bounded hP hf hb.folded hγ hT hn, fun ε hε => ?_⟩
  filter_upwards [eventually_ge_atTop 2,compact_small hP hf hb hγ hd T ε hε] with n hn h
  exact finite_rate hT (fun t ht => (law hf.slice hb.folded hγ hn ht.1).symmetric)
    (fun t ht => version_density hP ht.1)
    (fun t ht => ⟨finite hP hf hb.folded hγ hn ht.1,h _ ht⟩)

end Continuation.CompactChaos
end FengWangKac.Boltzmann
