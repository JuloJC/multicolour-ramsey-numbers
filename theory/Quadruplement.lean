/-
  QUADRUPLEMENT : les trois faits (U), (A), (B) — vérification formelle en Lean 4 + Mathlib.
  Julien Courties et Claude, 29 novembre 2026.

  CADRE.  N est un entier impair. Une coloration de 4N sommets (numérotés 0, 1, …, 4N − 1) est donnée
  par la couleur `col D` de chaque longueur D (0 < D < 4N) : l'arête {x, y} a la couleur de |x − y|.
  C'est exactement ce qu'est un « atome » d'atomes.txt (la suite de chiffres donne col 1, col 2, …).
  On fixe une couleur c.

  • Une CLIQUE de la couleur c (`CliqueG`) est un ensemble S de sommets dont toutes les distances
    deux à deux ont la couleur c.
  • Le graphe H a pour sommets les restes modulo N. Deux restes r ≠ r′ y sont reliés (`AdjH`) s'il
    existe une longueur D de couleur c, NON congrue à 2 modulo 4, dont le reste modulo N est la
    différence de r et r′ (dans un sens ou dans l'autre). Une clique de H s'appelle `CliqueH`.
    C'est le graphe H que construit la « méthode 1 » du programme Verif_quadruplements.cpp.

  LES TROIS FAITS.  On suppose que toute clique de H a au plus w sommets.
    (B) `fait_B`  : si la longueur 2N n'a pas la couleur c, toute clique de la couleur c a au plus
                    2w sommets.
    (U) `fait_U`  : si les longueurs N et 3N n'ont pas la couleur c, et qu'aucune longueur congrue à 2
                    modulo 4 n'a la couleur c, toute clique de la couleur c a au plus w sommets.
    (A) `fait_A`  : si les longueurs N et 3N n'ont pas la couleur c, et qu'aucune longueur congrue à 2
                    modulo 4, sauf peut-être 2N, n'a la couleur c, toute clique de la couleur c a au
                    plus max(w + 1, 4) sommets ; et au plus 2 sommets si H n'a aucune arête (`fait_A0`).

  Ce fichier ne dit rien d'un atome en particulier : il certifie le RAISONNEMENT. Pour un atome
  donné, il reste à calculer les longueurs en question et la plus grande clique de H (un graphe
  quatre fois plus petit) : c'est ce que fait le programme, en quelques secondes.
-/
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.LinearCombination

open Finset

namespace Quadruplement

/-- L'écart |x − y| entre deux sommets. -/
def ecart (x y : ℕ) : ℕ := x - y + (y - x)

lemma ecart_comm (x y : ℕ) : ecart x y = ecart y x := by unfold ecart; omega

/-- Le reste de x − y modulo N, quand y ≤ x. -/
lemma sub_mod_formule (N x y : ℕ) (hN : 0 < N) (h : y ≤ x) :
    (x - y) % N = (x % N + N - y % N) % N := by
  have hx := Nat.div_add_mod x N
  have hy := Nat.div_add_mod y N
  have hym : y % N < N := Nat.mod_lt _ hN
  have hq : y / N ≤ x / N := Nat.div_le_div_right h
  have hle : N * (y / N) ≤ N * (x / N) := Nat.mul_le_mul_left N hq
  have hsub : N * (x / N - y / N) = N * (x / N) - N * (y / N) := Nat.mul_sub ..
  have e : x % N + N - y % N + N * (x / N - y / N) = (x - y) + N * 1 := by omega
  calc (x - y) % N = ((x - y) + N * 1) % N := by rw [Nat.add_mul_mod_self_left]
    _ = (x % N + N - y % N + N * (x / N - y / N)) % N := by rw [e]
    _ = (x % N + N - y % N) % N := by rw [Nat.add_mul_mod_self_left]

/-- Deux sommets différents de même reste modulo N sont à distance N, 2N ou 3N. -/
lemma dist_meme_reste (N : ℕ) {x y : ℕ} (hx : x < 4 * N) (hy : y < 4 * N) (hxy : x ≠ y)
    (hr : x % N = y % N) :
    ecart x y = N ∨ ecart x y = 2 * N ∨ ecart x y = 3 * N := by
  wlog h : y < x generalizing x y
  · have h' : x < y := by omega
    have := this hy hx (Ne.symm hxy) hr.symm h'
    rwa [ecart_comm] at this
  have hd : ecart x y = x - y := by unfold ecart; omega
  have hdvd : N ∣ x - y := (Nat.modEq_iff_dvd' h.le).mp hr.symm
  obtain ⟨k, hk⟩ := hdvd
  have hk4 : k < 4 := by
    by_contra hcon
    have h4 : 4 ≤ k := by omega
    have := Nat.mul_le_mul_left N h4
    omega
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0
      simp at hk
      omega
    · exact h0
  rw [hd]
  interval_cases k <;> omega

/-- À distance 2N (N impair), la classe modulo 4 change de 2. -/
lemma classe_dist2N {a b N : ℕ} (hN : N % 2 = 1) (h : ecart a b = 2 * N) :
    b % 4 = (a % 4 + 2) % 4 := by
  unfold ecart at h; omega

/-- Si la distance n'est pas congrue à 2 modulo 4, les classes ne diffèrent pas de 2. -/
lemma classe_ne {x y : ℕ} (h : ecart x y % 4 ≠ 2) : y % 4 ≠ (x % 4 + 2) % 4 := by
  unfold ecart at h; omega

variable (N c : ℕ) (col : ℕ → ℕ)

/-- Deux restes r, r′ sont reliés dans H. -/
def AdjH (r r' : ℕ) : Prop :=
  ∃ D, 0 < D ∧ D < 4 * N ∧ D % 4 ≠ 2 ∧ col D = c ∧
    (D % N = (r + N - r') % N ∨ D % N = (r' + N - r) % N)

/-- S est une clique de la couleur c dans la coloration de 4N sommets. -/
def CliqueG (S : Finset ℕ) : Prop :=
  (∀ x ∈ S, x < 4 * N) ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → col (ecart x y) = c

/-- T est une clique de H (un ensemble de restes deux à deux reliés). -/
def CliqueH (T : Finset ℕ) : Prop :=
  (∀ r ∈ T, r < N) ∧ ∀ r ∈ T, ∀ r' ∈ T, r ≠ r' → AdjH N c col r r'

/-- Deux sommets à une distance de couleur c non congrue à 2 modulo 4 : leurs restes sont reliés dans H. -/
lemma adjH_of_pair {x y : ℕ} (hN : 0 < N) (hx : x < 4 * N) (hy : y < 4 * N) (hxy : x ≠ y)
    (h4 : ecart x y % 4 ≠ 2) (hc : col (ecart x y) = c) :
    AdjH N c col (x % N) (y % N) := by
  refine ⟨ecart x y, ?_, ?_, h4, hc, ?_⟩
  · unfold ecart; omega
  · unfold ecart; omega
  · rcases Nat.lt_or_gt_of_ne hxy with h | h
    · right
      have hd : ecart x y = y - x := by unfold ecart; omega
      rw [hd]; exact sub_mod_formule N y x hN h.le
    · left
      have hd : ecart x y = x - y := by unfold ecart; omega
      rw [hd]; exact sub_mod_formule N x y hN h.le

open Classical in
/-- Le reste r porte deux sommets de S, ou bien un sommet dont la classe modulo 4 vérifie Q. -/
def Porte (S : Finset ℕ) (Q : ℕ → Prop) (r : ℕ) : Prop :=
  2 ≤ (S.filter (fun x => x % N = r)).card ∨ ∃ x ∈ S, x % N = r ∧ Q (x % 4)

open Classical in
/-- Cœur du fait (B) : les restes qui portent deux sommets, ou un sommet de classe « Q », forment une
clique de H, dès que deux classes « Q » ne diffèrent jamais de 2. -/
lemma clique_porte (hN : 0 < N) (S : Finset ℕ) (hlt : ∀ x ∈ S, x < 4 * N)
    (hcl : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → col (ecart x y) = c)
    (himp : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x % N = y % N → ecart x y % 2 = 1)
    (Q : ℕ → Prop) (hQ : ∀ x y : ℕ, Q (x % 4) → Q (y % 4) → ecart x y % 4 ≠ 2) :
    CliqueH N c col ((S.image (fun x => x % N)).filter (Porte N S Q)) := by
  have hadj : ∀ x ∈ S, ∀ y ∈ S, x % N ≠ y % N → ecart x y % 4 ≠ 2 →
      AdjH N c col (x % N) (y % N) := by
    intro x hx y hy hr h4
    have hxy : x ≠ y := fun h => hr (by rw [h])
    exact adjH_of_pair N c col hN (hlt x hx) (hlt y hy) hxy h4 (hcl x hx y hy hxy)
  constructor
  · intro r hr
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hr).1
    exact Nat.mod_lt _ hN
  · intro r hr r' hr' hne
    obtain ⟨hrR, hrP⟩ := Finset.mem_filter.mp hr
    obtain ⟨hrR', hrP'⟩ := Finset.mem_filter.mp hr'
    obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hrR
    obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.mp hrR'
    rcases hrP with hdbl | ⟨x1, hx1, hx1r, hx1Q⟩
    · -- le reste de x0 porte deux sommets a, b (à distance impaire)
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hdbl)
      obtain ⟨haS, har⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbS, hbr⟩ := Finset.mem_filter.mp hb
      have hodd := himp a haS b hbS hab (har.trans hbr.symm)
      have hou : ecart a y0 % 4 ≠ 2 ∨ ecart b y0 % 4 ≠ 2 := by
        unfold ecart at hodd ⊢; omega
      rcases hou with h | h
      · have := hadj a haS y0 hy0 (by rw [har]; exact hne) h
        rwa [har] at this
      · have := hadj b hbS y0 hy0 (by rw [hbr]; exact hne) h
        rwa [hbr] at this
    · rcases hrP' with hdbl' | ⟨y1, hy1, hy1r, hy1Q⟩
      · -- le reste de y0 porte deux sommets a, b
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hdbl')
        obtain ⟨haS, har⟩ := Finset.mem_filter.mp ha
        obtain ⟨hbS, hbr⟩ := Finset.mem_filter.mp hb
        have hodd := himp a haS b hbS hab (har.trans hbr.symm)
        have hou : ecart x0 a % 4 ≠ 2 ∨ ecart x0 b % 4 ≠ 2 := by
          unfold ecart at hodd ⊢; omega
        rcases hou with h | h
        · have := hadj x0 hx0 a haS (by rw [har]; exact hne) h
          rwa [har] at this
        · have := hadj x0 hx0 b hbS (by rw [hbr]; exact hne) h
          rwa [hbr] at this
      · -- deux sommets de classes « Q »
        have h4 := hQ x1 y1 hx1Q hy1Q
        have := hadj x1 hx1 y1 hy1 (by rw [hx1r, hy1r]; exact hne) h4
        rwa [hx1r, hy1r] at this

open Classical in
/-- **Fait (B).** Si la longueur 2N n'a pas la couleur c et si toute clique de H a au plus w sommets,
alors toute clique de la couleur c a au plus 2w sommets. -/
theorem fait_B (hNodd : N % 2 = 1) (h2N : col (2 * N) ≠ c) (w : ℕ)
    (hH : ∀ T : Finset ℕ, CliqueH N c col T → T.card ≤ w)
    (S : Finset ℕ) (hS : CliqueG N c col S) : S.card ≤ 2 * w := by
  obtain ⟨hlt, hcl⟩ := hS
  have hN : 0 < N := by omega
  -- deux sommets différents de même reste sont à distance impaire (N ou 3N)
  have himp : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x % N = y % N → ecart x y % 2 = 1 := by
    intro x hx y hy hxy hr
    have hcol := hcl x hx y hy hxy
    rcases dist_meme_reste N (hlt x hx) (hlt y hy) hxy hr with h | h | h
    · rw [h]; exact hNodd
    · rw [h] at hcol; exact absurd hcol h2N
    · rw [h]; omega
  have h1 := hH _ (clique_porte N c col hN S hlt hcl himp (fun k => k < 2)
    (by intro x y hx hy; unfold ecart; omega))
  have h2 := hH _ (clique_porte N c col hN S hlt hcl himp (fun k => 2 ≤ k)
    (by intro x y hx hy; unfold ecart; omega))
  -- comptage reste par reste
  have hcard : S.card = ∑ r ∈ S.image (fun x => x % N), (S.filter (fun x => x % N = r)).card :=
    Finset.card_eq_sum_card_fiberwise (fun x hx => Finset.mem_image_of_mem _ hx)
  have hpt : ∀ r ∈ S.image (fun x => x % N), (S.filter (fun x => x % N = r)).card ≤
      (if Porte N S (fun k => k < 2) r then 1 else 0) +
      (if Porte N S (fun k => 2 ≤ k) r then 1 else 0) := by
    intro r hr
    have hle2 : (S.filter (fun x => x % N = r)).card ≤ 2 := by
      by_contra hcon
      obtain ⟨a, ha, b, hb, d, hd, hab, had, hbd⟩ := Finset.two_lt_card.mp (Nat.lt_of_not_le hcon)
      obtain ⟨haS, har⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbS, hbr⟩ := Finset.mem_filter.mp hb
      obtain ⟨hdS, hdr⟩ := Finset.mem_filter.mp hd
      have e1 := himp a haS b hbS hab (har.trans hbr.symm)
      have e2 := himp a haS d hdS had (har.trans hdr.symm)
      have e3 := himp b hbS d hdS hbd (hbr.trans hdr.symm)
      unfold ecart at e1 e2 e3; omega
    by_cases hd2 : 2 ≤ (S.filter (fun x => x % N = r)).card
    · have p1 : Porte N S (fun k => k < 2) r := Or.inl hd2
      have p2 : Porte N S (fun k => 2 ≤ k) r := Or.inl hd2
      split_ifs
      omega
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
      by_cases hx4 : x % 4 < 2
      · have p1 : Porte N S (fun k => k < 2) (x % N) := Or.inr ⟨x, hx, rfl, hx4⟩
        split_ifs <;> omega
      · have p2 : Porte N S (fun k => 2 ≤ k) (x % N) := Or.inr ⟨x, hx, rfl, by omega⟩
        split_ifs <;> omega
  calc S.card = ∑ r ∈ S.image (fun x => x % N), (S.filter (fun x => x % N = r)).card := hcard
    _ ≤ ∑ r ∈ S.image (fun x => x % N),
          ((if Porte N S (fun k => k < 2) r then 1 else 0) +
           (if Porte N S (fun k => 2 ≤ k) r then 1 else 0)) := Finset.sum_le_sum hpt
    _ = ((S.image (fun x => x % N)).filter (Porte N S (fun k => k < 2))).card +
        ((S.image (fun x => x % N)).filter (Porte N S (fun k => 2 ≤ k))).card := by
          rw [Finset.sum_add_distrib, Finset.card_filter, Finset.card_filter]
    _ ≤ w + w := Nat.add_le_add h1 h2
    _ = 2 * w := by ring

/-- Sous les hypothèses communes à (U) et (A) : deux sommets de restes différents d'une clique ont
leurs restes reliés dans H, et leur distance n'est pas congrue à 2 modulo 4. -/
lemma restes_relies (hNodd : N % 2 = 1)
    (h2 : ∀ D, 0 < D → D < 4 * N → D % 4 = 2 → D ≠ 2 * N → col D ≠ c)
    (S : Finset ℕ) (hlt : ∀ x ∈ S, x < 4 * N)
    (hcl : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → col (ecart x y) = c) :
    ∀ x ∈ S, ∀ y ∈ S, x % N ≠ y % N →
      ecart x y % 4 ≠ 2 ∧ AdjH N c col (x % N) (y % N) := by
  intro x hx y hy hr
  have hN : 0 < N := by omega
  have hxy : x ≠ y := fun h => hr (by rw [h])
  have hcol := hcl x hx y hy hxy
  have hxl := hlt x hx
  have hyl := hlt y hy
  have h4 : ecart x y % 4 ≠ 2 := by
    intro h4
    have hne2N : ecart x y ≠ 2 * N := by
      intro h2N
      apply hr
      rcases Nat.lt_or_gt_of_ne hxy with h | h
      · have : y = x + 2 * N := by unfold ecart at h2N; omega
        rw [this, Nat.add_mul_mod_self_right]
      · have : x = y + 2 * N := by unfold ecart at h2N; omega
        rw [this, Nat.add_mul_mod_self_right]
    exact h2 _ (by unfold ecart; omega) (by unfold ecart; omega) h4 hne2N hcol
  exact ⟨h4, adjH_of_pair N c col hN hxl hyl hxy h4 hcol⟩

/-- Sous les mêmes hypothèses, les restes des sommets d'une clique forment une clique de H. -/
lemma clique_restes (hNodd : N % 2 = 1)
    (h2 : ∀ D, 0 < D → D < 4 * N → D % 4 = 2 → D ≠ 2 * N → col D ≠ c)
    (S : Finset ℕ) (hlt : ∀ x ∈ S, x < 4 * N)
    (hcl : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → col (ecart x y) = c) :
    CliqueH N c col (S.image (fun x => x % N)) := by
  have hN : 0 < N := by omega
  constructor
  · intro r hr
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hr
    exact Nat.mod_lt _ hN
  · intro r hr r' hr' hne
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hr'
    exact (restes_relies N c col hNodd h2 S hlt hcl x hx y hy hne).2

/-- **Fait (U).** Si les longueurs N et 3N n'ont pas la couleur c, si aucune longueur congrue à 2 modulo 4
n'a la couleur c, et si toute clique de H a au plus w sommets, alors toute clique de la couleur c a au
plus w sommets. -/
theorem fait_U (hNodd : N % 2 = 1) (hN1 : col N ≠ c) (h3N : col (3 * N) ≠ c)
    (h2 : ∀ D, 0 < D → D < 4 * N → D % 4 = 2 → col D ≠ c) (w : ℕ)
    (hH : ∀ T : Finset ℕ, CliqueH N c col T → T.card ≤ w)
    (S : Finset ℕ) (hS : CliqueG N c col S) : S.card ≤ w := by
  obtain ⟨hlt, hcl⟩ := hS
  have h2N : col (2 * N) ≠ c := h2 (2 * N) (by omega) (by omega) (by omega)
  have hinj : Set.InjOn (fun x => x % N) (S : Set ℕ) := by
    intro x hx y hy hr
    by_contra hxy
    have hcol := hcl x hx y hy hxy
    rcases dist_meme_reste N (hlt x hx) (hlt y hy) hxy hr with h | h | h <;> rw [h] at hcol
    · exact hN1 hcol
    · exact h2N hcol
    · exact h3N hcol
  have hcl' := clique_restes N c col hNodd (fun D h0 h4 hm _ => h2 D h0 h4 hm) S hlt hcl
  have := hH _ hcl'
  rwa [Finset.card_image_of_injOn hinj] at this

open Classical in
/-- **Fait (A).** Si les longueurs N et 3N n'ont pas la couleur c, si aucune longueur congrue à 2 modulo 4,
sauf peut-être 2N, n'a la couleur c, et si toute clique de H a au plus w sommets, alors toute clique de
la couleur c a au plus max(w + 1, 4) sommets. -/
theorem fait_A (hNodd : N % 2 = 1) (hN1 : col N ≠ c) (h3N : col (3 * N) ≠ c)
    (h2 : ∀ D, 0 < D → D < 4 * N → D % 4 = 2 → D ≠ 2 * N → col D ≠ c) (w : ℕ)
    (hH : ∀ T : Finset ℕ, CliqueH N c col T → T.card ≤ w)
    (S : Finset ℕ) (hS : CliqueG N c col S) : S.card ≤ max (w + 1) 4 := by
  obtain ⟨hlt, hcl⟩ := hS
  have hrel := restes_relies N c col hNodd h2 S hlt hcl
  have hR := hH _ (clique_restes N c col hNodd h2 S hlt hcl)
  -- deux sommets différents de même reste sont à distance 2N exactement
  have h2Neq : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x % N = y % N → ecart x y = 2 * N := by
    intro x hx y hy hxy hr
    have hcol := hcl x hx y hy hxy
    rcases dist_meme_reste N (hlt x hx) (hlt y hy) hxy hr with h | h | h
    · rw [h] at hcol; exact absurd hcol hN1
    · exact h
    · rw [h] at hcol; exact absurd hcol h3N
  -- un reste porte au plus deux sommets
  have hle2 : ∀ r, (S.filter (fun x => x % N = r)).card ≤ 2 := by
    intro r
    by_contra hcon
    obtain ⟨a, ha, b, hb, d, hd, hab, had, hbd⟩ := Finset.two_lt_card.mp (Nat.lt_of_not_le hcon)
    obtain ⟨haS, har⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbS, hbr⟩ := Finset.mem_filter.mp hb
    obtain ⟨hdS, hdr⟩ := Finset.mem_filter.mp hd
    have e1 := h2Neq a haS b hbS hab (har.trans hbr.symm)
    have e2 := h2Neq a haS d hdS had (har.trans hdr.symm)
    have e3 := h2Neq b hbS d hdS hbd (hbr.trans hdr.symm)
    unfold ecart at e1 e2 e3; omega
  have hcard : S.card = ∑ r ∈ S.image (fun x => x % N), (S.filter (fun x => x % N = r)).card :=
    Finset.card_eq_sum_card_fiberwise (fun x hx => Finset.mem_image_of_mem _ hx)
  -- |S| ≤ (nombre de restes) + (nombre de restes qui portent deux sommets)
  have hpt : ∀ r ∈ S.image (fun x => x % N), (S.filter (fun x => x % N = r)).card ≤
      1 + (if 2 ≤ (S.filter (fun x => x % N = r)).card then 1 else 0) := by
    intro r _
    have := hle2 r
    split_ifs <;> omega
  have hsum : S.card ≤ (S.image (fun x => x % N)).card +
      ((S.image (fun x => x % N)).filter
        (fun r => 2 ≤ (S.filter (fun x => x % N = r)).card)).card := by
    calc S.card = ∑ r ∈ S.image (fun x => x % N), (S.filter (fun x => x % N = r)).card := hcard
      _ ≤ ∑ r ∈ S.image (fun x => x % N),
            (1 + (if 2 ≤ (S.filter (fun x => x % N = r)).card then 1 else 0)) :=
          Finset.sum_le_sum hpt
      _ = _ := by rw [Finset.sum_add_distrib, Finset.card_filter]; simp
  by_cases hD : ((S.image (fun x => x % N)).filter
      (fun r => 2 ≤ (S.filter (fun x => x % N = r)).card)).card ≤ 1
  · have : S.card ≤ w + 1 := by omega
    exact le_trans this (le_max_left _ _)
  · -- deux restes différents r1, r2 portent chacun deux sommets : il n'y a alors aucun autre reste
    obtain ⟨r1, hr1, r2, hr2, hne⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_le hD)
    obtain ⟨_, hd1⟩ := Finset.mem_filter.mp hr1
    obtain ⟨_, hd2⟩ := Finset.mem_filter.mp hr2
    obtain ⟨a1, ha1, b1, hb1, hab1⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hd1)
    obtain ⟨a2, ha2, b2, hb2, hab2⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hd2)
    obtain ⟨ha1S, ha1r⟩ := Finset.mem_filter.mp ha1
    obtain ⟨hb1S, hb1r⟩ := Finset.mem_filter.mp hb1
    obtain ⟨ha2S, ha2r⟩ := Finset.mem_filter.mp ha2
    obtain ⟨hb2S, hb2r⟩ := Finset.mem_filter.mp hb2
    have c1 := classe_dist2N hNodd (h2Neq a1 ha1S b1 hb1S hab1 (ha1r.trans hb1r.symm))
    have c2 := classe_dist2N hNodd (h2Neq a2 ha2S b2 hb2S hab2 (ha2r.trans hb2r.symm))
    have n1 := classe_ne (hrel a1 ha1S a2 ha2S (by rw [ha1r, ha2r]; exact hne)).1
    have n2 := classe_ne (hrel b1 hb1S a2 ha2S (by rw [hb1r, ha2r]; exact hne)).1
    have hsub : S.image (fun x => x % N) ⊆ {r1, r2} := by
      intro r hr
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hr
      by_contra hcon
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcon
      obtain ⟨hz1, hz2⟩ := hcon
      have m1 := classe_ne (hrel a1 ha1S z hz (by rw [ha1r]; exact fun h => hz1 h.symm)).1
      have m2 := classe_ne (hrel b1 hb1S z hz (by rw [hb1r]; exact fun h => hz1 h.symm)).1
      have m3 := classe_ne (hrel a2 ha2S z hz (by rw [ha2r]; exact fun h => hz2 h.symm)).1
      have m4 := classe_ne (hrel b2 hb2S z hz (by rw [hb2r]; exact fun h => hz2 h.symm)).1
      omega
    have hRle : (S.image (fun x => x % N)).card ≤ 2 :=
      le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
    have hDle : ((S.image (fun x => x % N)).filter
        (fun r => 2 ≤ (S.filter (fun x => x % N = r)).card)).card ≤ 2 :=
      le_trans (Finset.card_filter_le _ _) hRle
    have : S.card ≤ 4 := by omega
    exact le_trans this (le_max_right _ _)

/-- **Fait (A), cas où H n'a aucune arête.** Toute clique de la couleur c a alors au plus 2 sommets. -/
theorem fait_A0 (hNodd : N % 2 = 1) (hN1 : col N ≠ c) (h3N : col (3 * N) ≠ c)
    (h2 : ∀ D, 0 < D → D < 4 * N → D % 4 = 2 → D ≠ 2 * N → col D ≠ c)
    (hvide : ∀ r r' : ℕ, r ≠ r' → ¬ AdjH N c col r r')
    (S : Finset ℕ) (hS : CliqueG N c col S) : S.card ≤ 2 := by
  obtain ⟨hlt, hcl⟩ := hS
  have hrel := restes_relies N c col hNodd h2 S hlt hcl
  by_contra hcon
  obtain ⟨a, ha, b, hb, d, hd, hab, had, hbd⟩ := Finset.two_lt_card.mp (Nat.lt_of_not_le hcon)
  -- les trois sommets ont le même reste (sinon H aurait une arête), donc sont deux à deux à distance 2N
  have same : ∀ x ∈ S, ∀ y ∈ S, x % N = y % N := by
    intro x hx y hy
    by_contra hne
    exact hvide _ _ hne (hrel x hx y hy hne).2
  have d2N : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ecart x y = 2 * N := by
    intro x hx y hy hxy
    have hcol := hcl x hx y hy hxy
    rcases dist_meme_reste N (hlt x hx) (hlt y hy) hxy (same x hx y hy) with h | h | h
    · rw [h] at hcol; exact absurd hcol hN1
    · exact h
    · rw [h] at hcol; exact absurd hcol h3N
  have e1 := d2N a ha b hb hab
  have e2 := d2N a ha d hd had
  have e3 := d2N b hb d hd hbd
  unfold ecart at e1 e2 e3; omega

end Quadruplement

#print axioms Quadruplement.fait_B
#print axioms Quadruplement.fait_U
#print axioms Quadruplement.fait_A
#print axioms Quadruplement.fait_A0
