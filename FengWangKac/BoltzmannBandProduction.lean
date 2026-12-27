import FengWangKac.BoltzmannBandBudget

/-! # An entropy-production estimate summable over dyadic energies -/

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

theorem BandBounds.large_production (h : BandBounds W f m δ s B)
    (hw : W.pair.Bounded R) (hn : 2 ≤ n) (hK : 0 ≤ K) (hx : SectorLaw (lowEnergy K n) x)
    (hF : EntropyPair x (tensorDensity f)) (hi : FiniteProduction W x f k)
    (he : 1 ≤ (n:ℝ)*bandTail δ m^8) :
    production W x f k ≤ bandLargeCost δ B K * m^(-s) * entropyScale x f := by
  have hm := high_masks (n := n) m (bandQuota δ B m) W
  have hu := hm.upper hw h.density h.active hn hx.integrable hx.nonneg hx.symmetric hi
  have hp := one_pos.trans_le h.level
  have hd := h.decay
  have ha := h.statistic hw hn he hF
  have ht := h.rare (by omega) he hF
  have hv := ht.scale (mul_nonneg (bandLoss_nonneg h.pos.le hK) (bandGrowth_pos s h.level).le)
  refine (hu.2.trans (hx.expected_upper_on hF (ha.add hv) hu.1 (fun _ hV =>
    h.large_pointwise hn he hK hV))).trans ?_
  have hc := envelopeCost_pos (bandVariance_nonneg hd h.pos.le)
  refine (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (bandTail_scaled hd h.level h.growth) hc.le) (entropyScale_nonneg hF)) le_rfl).trans_eq ?_
  unfold bandLargeCost bandGrowth
  field_simp

theorem BandBounds.small_production (h : BandBounds W f m δ s B)
    (hw : W.pair.Bounded R) (hn : 2 ≤ n) (hK : 0 ≤ K) (hx : SectorLaw (lowEnergy K n) x)
    (hF : EntropyPair x (tensorDensity f)) (hi : FiniteProduction W x f k)
    (he : (n:ℝ)*bandTail δ m^8 ≤ 1) :
    production W x f k ≤ bandSmallCost δ B K * m^(-s) * entropyScale x f := by
  haveI := particle_law_probability hF.integrable_left hF.nonneg hF.mass
  have hu := (masks_one W n).upper hw h.density h.active hn hx.integrable hx.nonneg hx.symmetric hi
  have hp := one_pos.trans_le h.level
  have hd := h.decay
  have hb := h.pos
  have hg := bandGrowth_pos s h.level
  have ht := h.all_high (by omega) he hF
  have hv := ht.scale (mul_nonneg (bandLoss_nonneg hb.le hK) hg.le)
  have hc := Expected.const (ParticleFisher.law x) ((B+B^2)*B*bandGrowth s m*bandTail δ m^16)
  refine (hu.2.trans (hx.expected_upper_on hF (hv.add hc) hu.1 (fun _ hV =>
    h.small_pointwise hn hK hV))).trans ?_
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (bandTail_small hd h.level
    (by omega) he hF) (by positivity : 0 ≤ (B+B^2)*B*bandGrowth s m))).trans_eq ?_
  unfold bandSmallCost bandGrowth
  field_simp

theorem BandBounds.production_le (h : BandBounds W f m δ s B)
    (hw : W.pair.Bounded R) (hn : 2 ≤ n) (hK : 0 ≤ K) (hx : SectorLaw (lowEnergy K n) x)
    (hF : EntropyPair x (tensorDensity f)) (hi : FiniteProduction W x f k) :
    production W x f k ≤ bandCost δ B K * m^(-s) * entropyScale x f := by
  have hp := one_pos.trans_le h.level
  have ht := entropyScale_nonneg hF
  rcases le_total 1 ((n:ℝ)*bandTail δ m^8) with he | he
  · exact (h.large_production hw hn hK hx hF hi he).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (bandSmallCost_nonneg h.decay h.pos.le hK)) (by positivity)) ht)
  exact (h.small_production hw hn hK hx hF hi he).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (bandLargeCost_nonneg h.decay h.pos.le hK)) (by positivity)) ht)

end FengWangKac.Boltzmann
