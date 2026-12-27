import FengWangKac.BoltzmannTimeAC
import FengWangKac.BoltzmannEntropyTime

/-! # Entropy balance almost everywhere in time on an invariant region -/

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

theorem TimeReference.local_bound (h : TimeReference u D a T R d M) :
    ∀ᵐ t ∂volume, t ∈ Ioo a T →
      ReferenceAt u (fun v => D t v / u t v) t R (max (max |log d| |log M|) (M/d)) := by
  filter_upwards [h.derivative] with t ht h'
  have hn : ∀ᶠ s in 𝓝 t, s ∈ Icc a T := Icc_mem_nhds h'.1 h'.2
  have he := Ioo_subset_Icc_self h'
  refine ⟨(abs_nonneg _).trans ((le_max_left _ _).trans (le_max_left _ _)),
    hn.mono h.density,?_,?_,?_,?_,?_⟩
  · filter_upwards [hn] with s hs v hv
    have hb := h.bounds s hs v hv
    apply le_trans _ (le_max_left _ _)
    rw [abs_le,neg_le]
    exact ⟨((neg_le_neg (log_le_log h.floor hb.1)).trans (neg_le_abs _)).trans (le_max_left _ _),
      ((log_le_log (h.floor.trans_le hb.1) hb.2).trans (le_abs_self _)).trans (le_max_right _ _)⟩
  · filter_upwards [hn.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs hne
    filter_upwards [h.difference hs he] with v hv hy
    have hz := abs_pos.mpr (sub_ne_zero.mpr (show s ≠ t from hne))
    simp only [slope_def_module,smul_eq_mul,abs_mul,abs_inv]
    apply le_trans _ (le_max_right _ _)
    rw [inv_mul_le_iff₀ hz]
    apply (log_distance h.floor (h.bounds s hs v hy).1 (h.bounds t he v hy).1).trans
    rw [← mul_div_assoc,mul_comm _ M]
    exact div_le_div_of_nonneg_right (hv hy) h.floor.le
  · exact (h.measurable_derivative.comp (measurable_const.prodMk measurable_id)).div
      (h.measurable.comp (measurable_const.prodMk measurable_id))
  · intro v hv
    have hf := (h.bounds t he v hv).1
    rw [abs_div,abs_of_pos (h.floor.trans_le hf)]
    exact ((div_le_div_of_nonneg_right (h.derivative_bound t he v hv) (h.floor.le.trans hf)).trans
      (div_le_div_of_nonneg_left (h.floor.le.trans h.constants) h.floor hf)).trans (le_max_right _ _)
  filter_upwards [ht h'] with v hv hy
  exact (hv hy).log ((h.density t he).pos v).ne'

theorem Sector.flow_entropy_ae (hs : Sector S R) (hn : 2 ≤ n) (hw : W.pair.Bounded L)
    (hr : TimeReference u D a T R c m) (hx : Band volume S d M x)
    (he : ExchangeableDensity x) (ha : 0 ≤ a) (k : Fin n) :
    ∀ᵐ t ∂volume, t ∈ Ioo a T →
      HasDerivAt (fun s => normalizedEntropy ((particleForm hn hw).flow s x) (tensorDensity (u s)))
        (entropyRate W ((particleForm hn hw).flow t x) (u t) (fun v => D t v / u t v) k) t := by
  filter_upwards [hr.local_bound] with t ht ht'
  exact hs.flow_derivative hn hw (ht ht') hx he (ha.trans_lt ht'.1) k

theorem Sector.matched_entropy_ae (hs : Sector S R) (hn : 2 ≤ n) (hw : W.pair.Bounded L)
    (hr : TimeReference u (fun t => Q W (u t) (u t)) a T R c m)
    (hx : Band volume S d M x) (he : ExchangeableDensity x) (ha : 0 ≤ a) (k : Fin n) :
    ∀ᵐ t ∂volume, t ∈ Ioo a T →
      HasDerivAt (fun s => normalizedEntropy ((particleForm hn hw).flow s x) (tensorDensity (u s)))
        (production W ((particleForm hn hw).flow t x) (u t) k) t := by
  filter_upwards [hs.flow_entropy_ae hn hw hr hx he ha k] with t ht ht'
  rw [← entropyRate_matched (hr.density t (Ioo_subset_Icc_self ht'))]
  exact ht ht'

end FengWangKac.Boltzmann
