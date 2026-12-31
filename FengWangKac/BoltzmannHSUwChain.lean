import FengWangKac.BoltzmannHSUwTail

/-! # Propagation of vanishing terminal expectations from asymptotic exponential tails -/
noncomputable section
open MeasureTheory Real Finset Filter
open scoped ENNReal Topology
namespace FengWangKac.Boltzmann.Continuation.Fluctuation
open Sharp Sharp.Rosenthal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {H : α × α → ℝ} {m r n : ℕ} {f g : α → ℝ}
  {w v z a b c d s t B C D K R M : ℝ}
variable {G : α × α → ℝ} {δ ε : ℝ}
open Set

variable {q J : ℝ → ℝ} {p : ℕ → ℝ → ℝ} {δ : ℕ → ℕ → ℝ} {T u x y : ℝ}

/-- An upper bound for a backward observable, tested on subintervals.
The primitive J records the total cost of the kernel on the reference flow. -/
structure Chain (q J : ℝ → ℝ) (T : ℝ) (r : ℕ) (d : ℝ) : Prop where
  nonneg : ∀ s ∈ Icc (0:ℝ) T, 0 ≤ q s
  continuous : ContinuousOn q (Icc 0 T)
  cost : ContinuousOn J (Icc 0 T)
  mono : MonotoneOn J (Icc 0 T)
  defect : 0 ≤ d
  step : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → ∀ M, (∀ z ∈ Icc s t, q z ≤ M) →
    q s ≤ q t + r * (J t - J s) * M + d

theorem Chain.small (h : Chain q J T r d) (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ T) (hc : r * (J t - J s) ≤ 1/2) :
    q s + 2*d ≤ 2 * (q t + 2*d) := by
  have hi : Icc s t ⊆ Icc (0:ℝ) T := Icc_subset_Icc hs ht
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hst) (h.continuous.mono hi)
  have hm' (z) (hz : z ∈ Icc x t) : q z ≤ q x := hm ⟨hx.1.trans hz.1,hz.2⟩
  have hq := h.step x t (hi hx).1 hx.2 ht _ hm'
  have hk : r * (J t - J x) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (h.mono (hi (left_mem_Icc.mpr hst)) (hi hx) hx.1) _) (by positivity)).trans hc
  linarith only [hq,mul_le_mul_of_nonneg_right hk (h.nonneg x (hi hx)),
    show q s ≤ q x from hm (left_mem_Icc.mpr hst)]

theorem Chain.iterate (h : Chain q J T r d) (hr : 0 < r) (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ T) (j : ℕ) (hc : r * (J t - J s) ≤ (j:ℝ)/2) :
    q s + 2*d ≤ 2^(j+1) * (q t + 2*d) := by
  induction j generalizing s with
  | zero =>
    norm_num at hc ⊢
    exact h.small hs hst ht (by linarith)
  | succ j ih =>
    by_cases h₀ : r * (J t - J s) ≤ 1/2
    · refine (h.small hs hst ht h₀).trans ?_
      have hu := h.nonneg t ⟨hs.trans hst,ht⟩
      have hd := h.defect
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact le_self_pow₀ (by norm_num) (by omega)
    have hi : Icc s t ⊆ Icc (0:ℝ) T := Icc_subset_Icc hs ht
    have hl : 0 < (r:ℝ) := by positivity
    have he : J s + (1/2)/r ∈ Icc (J s) (J t) := by
      refine ⟨le_add_of_nonneg_right (by positivity),?_⟩
      rw [← le_sub_iff_add_le',div_le_iff₀ hl]
      linarith
    obtain ⟨x,hx,hj⟩ := intermediate_value_Icc hst (h.cost.mono hi) he
    have hx' : r * (J x - J s) = 1/2 := by rw [hj,add_sub_cancel_left,mul_div_cancel₀ _ hl.ne']
    refine (h.small hs hx.1 (hi hx).2 hx'.le).trans ?_
    rw [pow_succ',mul_assoc]
    push_cast at hc
    exact mul_le_mul_of_nonneg_left (ih (hi hx).1 hx.2 (by linarith)) (by norm_num)

theorem fading (K : ℝ) :
    Tendsto (fun r : ℕ => 2^(r+1) * (0 + 2 * (0 + r * (K:ℝ) * (1/4)^r))) atTop (𝓝 0) := by
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 1 (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_const (4*K)
  rw [zero_mul] at ht
  refine ht.congr (fun r => ?_)
  rw [pow_one,pow_succ,show (1/2:ℝ) = 2 * (1/4) by norm_num,mul_pow]
  ring

/-- Arbitrarily high moments are needed only after the particle limit. -/
theorem propagate_small
    (h : ∀ r, 2 ≤ r → ∀ n, 2 ≤ n →
      Chain (p n) J T r (δ r n + r * K * (1/4)^r))
    (hd : ∀ r, 2 ≤ r → Tendsto (δ r) atTop (𝓝 0))
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (hc : J t - J s ≤ 1/2)
    (hp : Tendsto (fun n => p n t) atTop (𝓝 0)) :
    Tendsto (fun n => p n s) atTop (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro ε hε
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact hε.trans_le ((h 2 le_rfl n hn).nonneg s ⟨hs,hst.trans ht⟩)
  intro ε hε
  obtain ⟨r,hr,hε'⟩ := ((eventually_ge_atTop 2).and ((fading K).eventually
    (gt_mem_nhds hε))).exists
  have hh := (hp.add (((hd r hr).add_const ((r:ℝ)*K*(1/4)^r)).const_mul 2)).const_mul
    ((2:ℝ)^(r+1))
  filter_upwards [eventually_ge_atTop 2,hh.eventually (gt_mem_nhds hε')] with n hn hz
  have he : r * (J t - J s) ≤ (r:ℝ)/2 := by nlinarith [Nat.cast_nonneg (α := ℝ) r]
  refine lt_of_le_of_lt ?_ hz
  exact (le_add_of_nonneg_right (mul_nonneg (by norm_num) (h r hr n hn).defect)).trans
    ((h r hr n hn).iterate (by omega) hs hst ht r he)

theorem propagate_n
    (h : ∀ r, 2 ≤ r → ∀ n, 2 ≤ n →
      Chain (p n) J T r (δ r n + r * K * (1/4)^r))
    (hd : ∀ r, 2 ≤ r → Tendsto (δ r) atTop (𝓝 0))
    (hp : Tendsto (fun n => p n T) atTop (𝓝 0))
    (hs : 0 ≤ s) (hst : s ≤ T)
    (j : ℕ) (hc : J T - J s ≤ (j:ℝ)/2) :
    Tendsto (fun n => p n s) atTop (𝓝 0) := by
  induction j generalizing s with
  | zero =>
    norm_num at hc
    exact propagate_small h hd hs hst le_rfl (by linarith) hp
  | succ j ih =>
    by_cases h₀ : J T - J s ≤ 1/2
    · exact propagate_small h hd hs hst le_rfl h₀ hp
    have hj := ((h 2 le_rfl 2 le_rfl).cost.mono (Icc_subset_Icc hs (le_refl T)))
    have he : J s + 1/2 ∈ Icc (J s) (J T) := ⟨by linarith,by linarith⟩
    obtain ⟨x,hx,hx'⟩ := intermediate_value_Icc hst hj he
    push_cast at hc
    exact propagate_small h hd hs hx.1 hx.2 (by linarith)
      (ih (hs.trans hx.1) hx.2 (by linarith))

theorem propagate
    (h : ∀ r, 2 ≤ r → ∀ n, 2 ≤ n →
      Chain (p n) J T r (δ r n + r * K * (1/4)^r))
    (hd : ∀ r, 2 ≤ r → Tendsto (δ r) atTop (𝓝 0))
    (hp : Tendsto (fun n => p n T) atTop (𝓝 0)) (hT : 0 ≤ T) :
    Tendsto (fun n => p n 0) atTop (𝓝 0) := by
  obtain ⟨j,hj⟩ := exists_nat_ge (2 * (J T - J 0))
  exact propagate_n h hd hp le_rfl hT j (by linarith)

end FengWangKac.Boltzmann.Continuation.Fluctuation
