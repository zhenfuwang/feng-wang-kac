import FengWangKac.BoltzmannSpreadRadii

/-! # A single spreading step with constants independent of time, height and radius -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Spread
open LongTime Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {z y : Velocity} {U : Frame} {X₀ : Spin} {κ η d₀ ρ : ℝ} {j₀ k₀ : ℕ}

theorem step_cost (hp : 0 ≤ B) (hk : 0 < K) (hl : K+B*K < a*boost/80)
    (hm : 0 < m) (he : ε ∈ Ioc (0:ℝ) (1/32)) :
    K*m^2*ε^5/ε + B*(K*m^2*ε^5) < a*(ε/20)*(boost*m^2*ε^3)/4 := by
  have h := he.1
  have hh : K*m^2*ε^5/ε = K*m^2*ε^4 := by field_simp
  rw [hh]
  have hw : ε^5 ≤ ε^4 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (by positivity) (by linarith [he.2])
  linarith only [mul_lt_mul_of_pos_right hl (by positivity : 0 < m^2*ε^4),
    mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ B*K*m^2)]

theorem expansion (hu : Regular b γ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hB : CubicBound u B) :
    ∃ K ∈ Ioc (0:ℝ) (1/4), ∀ {s R m ε : ℝ}, 1 ≤ s → 1 ≤ R →
      m ∈ Ioc (0:ℝ) 1 → ε ∈ Ioc (0:ℝ) (1/32) → BallBound u s R m →
      BallBound u (s+ε) (outer (2*ε) R) (K*m^2*ε^6) := by
  have ha := angularDensity_pos hb.lower_pos ν₀
  have hb' := boost_pos
  have hp := cubic_price hu hB
  obtain ⟨K,hK,hk⟩ := small_slope hp
    (show 0 < angularDensity l ν₀ * boost / 80 by positivity)
    (show (0:ℝ) < 1/4 by norm_num)
  refine ⟨K,hK,?_⟩
  intro s R m ε hs hR hm he hi t ht v hv
  have hK' := hK.1
  have hm' := hm.1
  have he' := he.1
  have hR' : 0 < R := by linarith
  have hw := hR.trans (radius_grows hR'.le (by linarith [he.2] : ε ≤ 1/16))
  have hx : K*m^2*ε^6 ≤ K*m^2*ε^5 * cap (outer ε R) v := by
    rw [pow_succ ε 5,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (inside_cap hR he' he.2 hv) (by positivity)
  refine hx.trans (barrier hu hb hγ hB hs hw (by positivity) he' (by positivity)
    (by linarith [he.2]) (by positivity) (step_cost hp hK' hk hm' he) ?_ ht v)
  intro x hxt w hw' d hd
  obtain ⟨_,_,_,_,_,hf⟩ := hu.slice (by linarith : 0 ≤ x)
  exact large_gain (background hf) hγ hm'.le (hi x hxt) hR he' he.2 hw'.le
    hd.1 (hd.2.trans (height_limit hK hm he 5))

end Spread

end FengWangKac.Boltzmann
