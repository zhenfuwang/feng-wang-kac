import FengWangKac.BoltzmannEntropyLipschitz
import FengWangKac.BoltzmannIntegralAE

/-! # Integrated particle entropy balances on every time subinterval -/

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
variable {D : ℝ → Velocity → ℝ} {T s c m : ℝ}

namespace Sector

theorem entropy_balance (hs : Sector S R) (hn : 2 ≤ n) (hw : W.pair.Bounded L)
    (hr : TimeReference u D a T R c m) (hx : Band volume S d M x)
    (he : ExchangeableDensity x) (ha : 0 ≤ a) (k : Fin n) (hl : a ≤ s)
    (hst : s ≤ t) (ht : t ≤ T) :
    let F := fun r => (particleForm hn hw).flow r x
    let H := fun r => normalizedEntropy (F r) (tensorDensity (u r))
    let J := fun r => entropyRate W (F r) (u r) (fun v => D r v / u r v) k
    IntervalIntegrable J volume s t ∧ (∫ r in s..t, J r) = H t - H s := by
  obtain ⟨_,h⟩ := hs.entropy_lipschitz hn hw hr hx ha
  apply integral_derivative_ae hst (h.mono (Icc_subset_Icc hl ht))
  filter_upwards [hs.flow_entropy_ae hn hw hr hx he ha k] with r hd h'
  exact hd (Ioo_subset_Ioo hl ht h')

theorem matched_balance (hs : Sector S R) (hn : 2 ≤ n) (hw : W.pair.Bounded L)
    (hr : TimeReference u (fun t => Q W (u t) (u t)) a T R c m)
    (hx : Band volume S d M x) (he : ExchangeableDensity x) (ha : 0 ≤ a)
    (k : Fin n) (hl : a ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    let F := fun r => (particleForm hn hw).flow r x
    let H := fun r => normalizedEntropy (F r) (tensorDensity (u r))
    let J := fun r => production W (F r) (u r) k
    IntervalIntegrable J volume s t ∧ (∫ r in s..t, J r) = H t - H s := by
  obtain ⟨_,h⟩ := hs.entropy_lipschitz hn hw hr hx ha
  apply integral_derivative_ae hst (h.mono (Icc_subset_Icc hl ht))
  filter_upwards [hs.matched_entropy_ae hn hw hr hx he ha k] with r hd h'
  exact hd (Ioo_subset_Ioo hl ht h')

end Sector
end FengWangKac.Boltzmann
