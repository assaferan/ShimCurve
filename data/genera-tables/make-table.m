The genera tables genera-D<order>-deg<deg>-k<k>-N<N>.m in this directory are written by WriteHeaderAndSubgroupsDataToFile (see generate.m) and loaded into gps_shimura_test. <order> is the order label: discB for a maximal order (genera-D6-deg1-k1-N3.m), discB.discO for an Eichler order (genera-D6.30-deg1-k1-N3.m). k is the class of (O, +-mu) in PolarizedOrderClasses, the last component of mu_label; every class is tabulated. The first row names the columns, the second gives their postgres types, the third is empty; the rows are separated by '?'.

These are the descriptions of the columns that describe X_H as a cover of Gamma_mu\H, Gamma_mu = O^1 <w_d : d in W'> with W' the Atkin-Lehner classes of Aut(O,mu):
col_desc = {
 'base_genus': 'the genus h of Gamma_mu\\H, the curve that X_H covers; ram_data_elts begins with 2*base_genus hyperbolic entries',
 'ram_data_elts': 'the monodromy of X_H -> Gamma_mu\\H at the standard generators a_1, b_1, ..., a_h, b_h, e_1, ..., e_r of Gamma_mu (h = base_genus), as permutations of the fuchsian_index sheets, each encoded by its rank in the Lehmer code (EncodePerm; DecodePerm(x, fuchsian_index) inverts it): [alpha_1, beta_1, ..., alpha_h, beta_h, sigma_1, ..., sigma_r]. The first 2*base_genus entries are the images of the hyperbolic generators; sigma_j is the monodromy at the elliptic point of e_j, the e_j ordered by increasing order. They satisfy prod_i [alpha_i, beta_i] * prod_j sigma_j = 1, with [x, y] = x*y*x^-1*y^-1 and products in Magma\'s convention (x*y applies x first)'}

A copy of gps_shimura_test created before base_genus existed needs the column (type integer), and the new description of ram_data_elts:
db.gps_shimura_test.add_column('base_genus', 'integer', description=col_desc['base_genus'])
db.gps_shimura_test.column_description('ram_data_elts', description=col_desc['ram_data_elts'])

then the files are loaded as for quaternion_orders (see data/quaternion-orders/make-table.m), with sep='?'.
