
db.create_table?

Let’s give the example of making a database of polarized quaternion orders:

this makes the columns and the type in postgres; the two .txt files copied below are written by EnumerateOmuTxt ('|'-separated; quaternion-orders-polarized.m from EnumerateOmu holds the same rows '?'-separated) and have one row per isomorphism class of polarized orders (O, +-mu) of each degree, for maximal orders and Eichler orders of squarefree level
label ? order_label ? mu ? deg_mu ? nrd_mu ? AutmuO_size ? AutmuO_label ? AutmuO_is_cyclic ? AutmuO_generators ? Gerby_gen ? class_index ? disc_S ? anticommutant_form ? twobit ? is_twisting ? num_pollack
text ? text ? integer[] ? integer ? integer ? integer ? text ? boolean ? integer[] ? integer[] ? smallint ? integer ? integer[] ? integer[] ? boolean ? integer

search_cols = {'text' : ['label','order_label','AutmuO_label'], 'integer': ['deg_mu','nrd_mu','AutmuO_size','disc_S','num_pollack'], 'smallint': ['class_index'], 'integer[]': ['mu','AutmuO_generators','Gerby_gen','anticommutant_form','twobit'], 'boolean':['AutmuO_is_cyclic','is_twisting']}
 
these are the descriptions of the columns
col_desc = {
 'label': 'the label discB.discO.deg_mu.class_index of the polarized quaternion order; a maximal order has discO = discB (6.6.2.1), an Eichler order of level N has discO = discB*N (6.30.1.1)',
 'order_label': 'the label of the quaternion order',
 'mu': 'the polarized element mu, written in terms of the basis of O stored in quaternion_orders; it is the representative of the class: mu = deg_mu*nu with nu the element of the class least for the majorant of the standard form of B, then by its coordinates in 1, i, j, k, signed so that the first nonzero one is positive',
 'deg_mu': 'the degree of the polarized element mu',
 'nrd_mu': 'as currently stored, the reduced norm of nu = mu/deg_mu, that is disc(O)/deg_mu (the squarefree part of the reduced norm of mu); not settled: whether it should be the reduced norm of mu, deg_mu*disc(O), awaits sign-off (D49 in the shimcurve_tickets decision register)',
 'AutmuO_size': 'the size of AutmuO',
 'AutmuO_label': 'the group label of AutmuO',
 'AutmuO_is_cyclic': 'whether AutmuO is cyclic',
 'AutmuO_generators': 'generators of AutmuO, each written as a primitive integral vector in the basis of B',
 'Gerby_gen': 'a generator of the kernel of the map from AutmuO to the automorphism group of the coarse Shimura curve, cyclic of order 1, 2 or 3; it is the class of a unit of O, written as a primitive integral vector in the basis of B, like AutmuO_generators ({1,0,0,0} when the kernel is trivial)',
 'class_index': 'the index k of the class among the isomorphism classes of polarized orders (O, +-mu) of this degree, ordered by |disc_S|, then anticommutant_form, then twobit',
 'disc_S': 'the discriminant of the quadratic order S = O meet Q(mu)',
 'anticommutant_form': 'the positive definite binary form [a,b,c] given by -nrd on the elements of O anticommuting with mu, reduced up to GL2(Z) (the least of the reductions of [a,b,c] and [a,-b,c])',
 'twobit': 'the class of x modulo 2 in the anticommutant lattice with (1+x)/2 in O, as coordinates [s,t] in a basis of that lattice with Gram matrix anticommutant_form (the least such over those bases), or {} if there is none',
 'is_twisting': 'whether some element of AutmuO anticommutes with mu',
 'num_pollack': 'the number of O^x-conjugacy classes of +-mu (pairs of Pollack classes, i.e. principal polarizations on a fixed abelian surface for degree 1) in this isomorphism class; it is [W:W_0] with W = N(O)/Q^x O^x and W_0 the image of AutmuO in W' }

now we can create the table
db.create_table('quaternion_orders_polarized', search_columns = search_cols, label_col = 'label', table_description = 'a table of polarized quaternion orders', col_description = col_desc)

now copy the file from somewhere with the data which must be in the correct format for postgres to work with it and the table to accept it.
db.quaternion_orders_polarized.copy_from('../ShimCurve/data/quaternion-orders/quaternion-maximal-orders-polarized.txt', sep='|')
db.quaternion_orders_polarized.copy_from('../ShimCurve/data/quaternion-orders/quaternion-Eichler-orders-polarized.txt', sep='|')
db.quaternion_orders.copy_from('../ShimCurve/data/quaternion-orders/quaternion-orders.m', sep='?')

