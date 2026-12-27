import FengWangKac.BoltzmannEquilibrium

/-! # Entropy contraction on an invariant region without normalizing its mass -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B : ℝ → ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {X Y : ℝ → State n} {C' a' : ℝ}
variable {g : Velocity → ℝ} {d m l r δ q : ℝ}

theorem Sector.equilibrium_balance (hS : Sector S R)
    (hx : Band volume S d M x) (hex : ExchangeableDensity x)
    (he : Equilibrium g) (hg : PositiveDensity g) (hm : Measurable g)
    (h : TwoGaussians g c C a A) (hn : 2 ≤ n) (hw : W.pair.Bounded L)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    let X := fun r => (particleForm hn hw).flow r x
    let D := fun r => dissipation W (X r) g
    IntervalIntegrable D volume s t ∧
      normalizedEntropy (X s) (tensorDensity g) - normalizedEntropy (X t) (tensorDensity g) =
        ∫ r in s..t, D r ∧ 0 ≤ ∫ r in s..t, D r := by
  intro X D
  let k : Fin n := ⟨0,by omega⟩
  have hu : GaussianCurve (fun _ => g) t c C a A :=
    ⟨hs.trans hst,hm.comp measurable_snd,fun _ _ => hg,fun _ _ => h⟩
  have hr := hu.reference hw (he.solves W t) R
  obtain ⟨hi,ht⟩ := hS.matched_balance hn hw hr hx hex le_rfl k hs hst le_rfl
  have hb := fun v (hv : ‖v‖ ≤ R) =>
    log_bound (h.floor_pos R) (show g v ∈ Icc (gaussianFloor c A R) C from
      ⟨h.local_floor hv,h.upper_const v⟩)
  have hp (r : ℝ) (hr : r ∈ Icc s t) : production W (X r) g k = -D r ∧ 0 ≤ D r := by
    have h₀ := hs.trans hr.1
    have hh := hS.flow_band hn hw hx h₀
    have hf := hS.finite_production hw hg hb hh k
    exact ⟨he.production_eq hg hn (flow_exchangeable hn hw h₀ hex) hf,
      dissipation_nonneg hf hg hh.nonneg hn⟩
  have hD : EqOn D (fun r => -production W (X r) g k) (Icc s t) := by
    intro r hrt
    simp only [(hp r hrt).1,neg_neg]
  refine ⟨hi.neg.congr ?_,?_,intervalIntegral.integral_nonneg hst (fun r hr => (hp r hr).2)⟩
  · rw [uIoc_of_le hst]
    intro r hr
    exact (hD (Ioc_subset_Icc_self hr)).symm
  rw [intervalIntegral.integral_congr (show EqOn D _ (uIcc s t) by
    rw [uIcc_of_le hst]; exact hD),intervalIntegral.integral_neg]
  exact (neg_sub _ _).symm.trans (congrArg Neg.neg ht.symm)

end FengWangKac.Boltzmann
