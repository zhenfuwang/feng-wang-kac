import FengWangKac.BoltzmannCompactChaosZone

/-! # Uniform initiation and propagation of lower bounds on velocity balls -/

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

open Spread Decay
variable {η : ℝ} {j : ℕ}

theorem seed (P : Scheme b γ f) (hb : PowerAngles b β ν₀ (π/2) l D) :
    ∃ s ≥ 1, ∃ m ∈ Ioc (0:ℝ) 1, ∀ n, BallBound (P.path n) s 1 m := by
  obtain ⟨_,_,_,_,hg⟩ := thermal_stationary P.heat (bulk f)
  obtain ⟨m,hm,hp⟩ := compact_floor (floor_of_bounds hg.bounds)
  obtain ⟨s,_,hs⟩ := P.uniform_l1 hb (show 0 < π*m/48 by positivity)
  have ha := angularDensity_pos hb.lower_pos ν₀
  obtain ⟨d,⟨hd,he⟩,hk⟩ := small_slope (price_pos P)
    (show 0 < angularDensity l ν₀ * (1/4) * (π*m^2/3) / 4 by positivity)
    (show 0 < min (m/4) 1 by positivity)
  have hs' : 1 ≤ max s 1 := le_max_right _ _
  refine ⟨max s 1 + 1,by linarith,d/2,⟨by positivity,by linarith [(le_min_iff.mp he).2]⟩,?_⟩
  intro n t ht v hv
  have hh : 1/2 ≤ Spread.cap 2 v := by
    refine le_trans ?_ (le_max_left _ _)
    linarith [pow_le_pow_left₀ (norm_nonneg _) hv 2]
  refine le_trans (show d/2 ≤ d*Spread.cap 2 v by nlinarith) ?_
  refine barrier P hb n hs' (by norm_num) hd.le one_pos (by norm_num) le_rfl
    (by positivity : 0 ≤ π*m^2/3) (by rwa [div_one]) ?_ ht v
  intro t' ht' z hz d' hd'
  obtain ⟨_,_,_,_,_,hf⟩ := P.slice n (by linarith : 0 ≤ t')
  exact seed_gain hf hg (P.kinetic n) hm hp hz.le hd'.1 (hd'.2.trans (le_min_iff.mp he).1)
    (hs n t' ((le_max_left _ _).trans ht'))

theorem expansion (P : Scheme b γ f) (hb : PowerAngles b β ν₀ (π/2) l D) :
    ∃ K ∈ Ioc (0:ℝ) (1/4), ∀ n, ∀ {s R m ε : ℝ}, 1 ≤ s → 1 ≤ R →
      m ∈ Ioc (0:ℝ) 1 → ε ∈ Ioc (0:ℝ) (1/32) → BallBound (P.path n) s R m →
      BallBound (P.path n) (s+ε) (outer (2*ε) R) (K*m^2*ε^6) := by
  have ha := angularDensity_pos hb.lower_pos ν₀
  have hb' := Spread.boost_pos
  have hp := price_pos P
  obtain ⟨K,hK,hk⟩ := small_slope hp
    (show 0 < angularDensity l ν₀ * Spread.boost / 80 by positivity)
    (show (0:ℝ) < 1/4 by norm_num)
  refine ⟨K,hK,?_⟩
  intro n s R m ε hs hR hm he hi t ht v hv
  have hK' := hK.1
  have hm' := hm.1
  have he' := he.1
  have hR' : 0 < R := by linarith
  have hw := hR.trans (radius_grows hR'.le (by linarith [he.2] : ε ≤ 1/16))
  have hx : K*m^2*ε^6 ≤ K*m^2*ε^5 * Spread.cap (outer ε R) v := by
    rw [pow_succ ε 5,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (inside_cap hR he' he.2 hv) (by positivity)
  refine hx.trans (barrier P hb n hs hw (by positivity) he' (by positivity)
    (by linarith [he.2]) (by positivity) (step_cost hp hK' hk hm' he) ?_ ht v)
  intro x hxt w hw' d hd
  obtain ⟨_,_,_,_,_,hf⟩ := P.slice n (by linarith : 0 ≤ x)
  exact large_gain (background hf) (P.kinetic n) hm'.le (hi x hxt) hR he' he.2 hw'.le
    hd.1 (hd.2.trans (height_limit hK hm he 5))

end Continuation.CompactChaos
end FengWangKac.Boltzmann
