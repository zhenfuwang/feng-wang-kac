import FengWangKac.BoltzmannHSUxDiscrepancy

/-! # The canonical fluctuation identity at a rough time slice -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace

namespace FengWangKac.Boltzmann.Continuation.Fluctuation
open Viscosity Viscosity.StrongLimit JointEntropyPair Sharp Sharp.Rosenthal Sums Appendix LongTime

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W W' : Rate} {V : Configuration n} {F G : Configuration n → ℝ}
variable {p : Pair} {x : Event} {Z : ℝ → ℝ}
variable {i j : Fin n} {z : State n}

theorem master_int (hi : PairIntegrable W f) (hp : PositiveDensity f) (n : ℕ) :
    Integrable (master W (tensorDensity (N := n) f)) :=
  (integrable_pairs (H := fun i j => Boltzmann.step W i j (tensorDensity (N := n) f))
    (fun _ _ h => step_int hi hp h.ne)).const_mul _

theorem master_excess (W : Rate) (hp : PositiveDensity f) (V : Configuration n) :
    master W (tensorDensity f) V = stat n (Boltzmann.excess W f) V * tensorDensity f V := by
  rw [master,stat,Sums.pairSum,mul_assoc,mul_comm (pairs _),pairs_mul _ (tensorDensity f V)]
  refine congrArg (_ * ·) (pairs_agree fun i j h => ?_)
  rw [step_product W h.ne,← excess_product hp,split_product h.ne V]
  change Boltzmann.excess W f (V i,V j) * _ * _ = _ * Boltzmann.excess W f (V i,V j)
  ring

theorem stat_centered (W : Rate) (f : Velocity → ℝ) (hn : 2 ≤ n) (V : Configuration n) :
    stat n (centered W f) V = stat n (Boltzmann.excess W f) V - ∑ i, projection W f (V i) := by
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have he : 0 < (n:ℝ)-1 := by linarith
  simp only [stat,Sums.pairSum,centered,sub_sub,Boltzmann.pairs_sub]
  rw [pair_projection (fun i => projection W f (V i)),mul_sub,inv_mul_cancel_left₀ he.ne']

theorem centered_identity (h : S.Limit φ u) (ht : 0 ≤ t) (hp : PositiveDensity (u t))
    (hn : 2 ≤ n) (hz : Subunit z) :
    pairingL1 z (tensorSlope n (u t) (Viscosity.flux b γ (u t))) -
      (∫ V, z V * master (full b γ) (tensorDensity (u t)) V) =
        -(∫ V, stat n (centered (full b γ) (u t)) V * z V ∂law (hp.law : Measure Velocity) n) := by
  let Y := tensorSlope n (u t) (Viscosity.flux b γ (u t))
  have hi := hz.paired (L1.integrable_coeFn Y)
  have hj := (master_int (pair_finite h ht) hp n).bdd_mul'
    (Lp.aestronglyMeasurable z) hz.bound
  rw [pairingL1,← integral_sub hi hj,tensor_law hp,← integral_neg]
  apply integral_congr_ae
  filter_upwards [tensor_derivative_eq h ht hp n] with V hv
  rw [hv,master_excess _ hp,stat_centered _ _ hn]
  ring

theorem tensor_bound (hp : PositiveDensity f) (hz : Subunit z) :
    ∀ᵐ V ∂law (hp.law : Measure Velocity) n, z V ∈ Icc (0:ℝ) 1 := by
  have ha : law (hp.law : Measure Velocity) n ≪ volume := by
    change Measure.pi (fun _ : Fin n => (hp.law : Measure Velocity)) ≪ volume
    rw [← hp.tensor_law n]
    exact withDensity_absolutelyContinuous _ _
  exact ha.ae_le hz

theorem tested_center (h : S.Limit φ u) (ht : 0 ≤ t) (hp : PositiveDensity (u t))
    (hn : 2 ≤ n) (hz : Subunit z) (hs : SquareAt (full b γ) (u t) R) (r : ℕ) :
    |pairingL1 z (tensorSlope n (u t) (Viscosity.flux b γ (u t))) -
      (∫ V, z V * master (full b γ) (tensorDensity (u t)) V)| ≤
        cutoff r R * pairingL1 z (tensorClass n (u t)) + cutoff r R * (1/4)^r +
          penalty (full b γ) n r (u t) R := by
  have hb := tensor_bound hp hz
  have hi : Integrable (fun V => z V) (law (hp.law : Measure Velocity) n) :=
    Integrable.of_bound (Lp.stronglyMeasurable z).aestronglyMeasurable 1
      (hb.mono fun V hv => (Real.norm_of_nonneg hv.1).trans_le hv.2)
  rw [centered_identity h ht hp hn hz,abs_neg,penalty_eq _ hp]
  refine (tested (canonical h ht hp) (hs.mem hp (h.density t ht).measurable) r R hi hb).trans_eq ?_
  rw [tensor_law hp]
  simp only [pairingL1]
  congr 3
  exact integral_congr_ae ((tensorClass_eq hp.integrable n).mono fun V hv => by simp only [hv,mul_comm])

def remainderCost (W W' : Rate) (n r : ℕ) (f : Velocity → ℝ) (R : ℝ) :=
  penalty W n r f R + n * (discrepancy W W' f / 2)

theorem remainder_nonneg (W W' : Rate) (n r : ℕ) (f : Velocity → ℝ) (R : ℝ) :
    0 ≤ remainderCost W W' n r f R :=
  add_nonneg (penalty_nonneg _ _ _ _ _) (mul_nonneg (by positivity)
    (div_nonneg (discrepancy_nonneg _ _ _) (by positivity)))

theorem differential_bound (h : S.Limit φ u) (ht : t ∈ Ioo 0 T) (hp : PositiveDensity (u t))
    (hn : 2 ≤ n) (hw : W.pair.Bounded L) (B₀ : Terminal n)
    (hs : SquareAt (full b γ) (u t) R) (r : ℕ) :
    |deriv (probe B₀ hn hw u T) t| ≤
      cutoff r R * probe B₀ hn hw u T t + cutoff r R * (1/4)^r +
        remainderCost (full b γ) W n r (u t) R := by
  let z := backward B₀ hn hw T t
  have hz := backward_subunit B₀ hn hw ht.2.le
  rw [(probe_tangent B₀ hn hw h ht hp).deriv,← sub_eq_add_neg]
  refine (abs_sub_le _ (∫ V, z V * master (full b γ) (tensorDensity (u t)) V) _).trans ?_
  rw [remainderCost,← add_assoc]
  exact add_le_add (tested_center h ht.1.le hp hn hz hs r)
    (tested_master_gap (pair_finite h ht.1.le) (pairIntegrable_of_bounded hw hp.integrable)
      hp hn hz)

end FengWangKac.Boltzmann.Continuation.Fluctuation
