import FengWangKac.BoltzmannSectorProduction
import FengWangKac.BoltzmannSectorMass
import FengWangKac.BoltzmannReferenceDerivative

/-! # The time derivative of relative entropy for a bounded jump equation -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j : Fin n} {W W' : Rate} {L M : ℝ}
variable {F G : Configuration n → ℝ} {x y : State n} {t : ℝ}
variable {b : Angular} {γ ε δ : ℝ}
variable {f : Velocity → ℝ} {a C : ℝ}
variable {S : Set (Configuration n)} {d R : ℝ} {X Y : ℝ → State n}
  {U : ℝ → Configuration n → ℝ}
variable {u : ℝ → Velocity → ℝ} {A : Velocity → ℝ} {k : Fin n}

def entropyRate (W : Rate) (F : Configuration n → ℝ) (f A : Velocity → ℝ) (k : Fin n) :=
  production W F f k + marginalMean F k (fun v => projection W f v - A v)

theorem entropyRate_eq (hi : FiniteProduction W F f k)
    (ha : Integrable (fun V => F V * A (V k))) :
    entropyRate W F f A k = normalization n * pairs (logPair W F (tensorDensity f)) -
      marginalMean F k A := by
  simp only [entropyRate,production,marginalMean,mul_sub]
  rw [integral_sub hi.first ha]
  ring

/-- A solution in L² can be tested by its log likelihood on the invariant set. -/
theorem entropy_derivative (hn : 2 ≤ n) (hs : Sector S R) (hw : W.pair.Bounded L)
    (hr : ReferenceAt u A t R C) (hx : ∀ᶠ s in 𝓝 t, Band volume S d M (X s))
    (hm : ∀ᶠ s in 𝓝 t, (∫ V, X s V) = ∫ V, X t V)
    (he : ExchangeableDensity (X t))
    (hd : HasDerivAt X (-(particleForm hn hw).op (X t)) t) (k : Fin n) :
    HasDerivAt (fun s => normalizedEntropy (X s) (tensorDensity (u s)))
      (entropyRate W (X t) (u t) A k) t := by
  obtain ⟨Y,y,hY,hy,hy'⟩ := hr.log_curve hs
  obtain ⟨v,hv,hh⟩ := relative_chain (U := fun s => tensorDensity (u s))
    hs.measurable hs.finite hd hY hx hm
    (hr.density.mono fun _ ha => tensorDensity_pos ha.pos) hy
  have h₀ := hx.self_of_nhds
  have hf := hr.density.self_of_nhds
  have hb := hr.logarithm.self_of_nhds
  have hi := hs.finite_production hw hf hb h₀ k
  have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [entropyRate_eq hi (hs.bounded_observable h₀ hr.measurable hr.bound k)]
  refine hh.congr_deriv ?_
  rw [hs.logarithmic_test hn hw hf hb h₀ hv,hs.reference_test h₀ he hr.measurable hr.bound hy' k,
    mul_sub,inv_mul_cancel_left₀ hn',normalization,mul_assoc]

theorem Sector.flow_derivative (hs : Sector S R) (hn : 2 ≤ n) (hw : W.pair.Bounded L)
    (hr : ReferenceAt u A t R C) (hx : Band volume S d M x) (he : ExchangeableDensity x)
    (ht : 0 < t) (k : Fin n) :
    HasDerivAt (fun s => normalizedEntropy ((particleForm hn hw).flow s x) (tensorDensity (u s)))
      (entropyRate W ((particleForm hn hw).flow t x) (u t) A k) t := by
  have hh := hs.flow_local hn hw hx ht
  exact entropy_derivative hn hs hw hr (hh.mono fun _ h => h.1) (hh.mono fun _ h => h.2)
    (flow_exchangeable hn hw ht.le he) ((particleForm hn hw).derivative x t) k

theorem entropyRate_matched (hf : PositiveDensity f) (W : Rate)
    (F : Configuration n → ℝ) (k : Fin n) :
    entropyRate W F f (fun v => Q W f f v / f v) k = production W F f k := by
  simp only [entropyRate,marginalMean,projection_eq hf,sub_self,mul_zero,integral_zero,add_zero]

end FengWangKac.Boltzmann
